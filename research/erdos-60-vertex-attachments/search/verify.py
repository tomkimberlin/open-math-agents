"""Reproduce the finite search and compare its output against independent cycle counts."""
import argparse
from itertools import combinations
from math import comb
from pathlib import Path
import random
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
# seed: (vertices, edges, initial squares, blocks with too many fixed squares)
EXPECTED = {
    'alt39': (39, 123, 2, 31465),
    'walk39': (39, 123, 4, 63491),
    'alt40': (40, 128, 4, 78666),
    'walk40': (40, 128, 4, 72791),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    lines = path.read_text().splitlines()
    n, m = map(int, lines[0].split())
    edges = [tuple(map(int, line.split())) for line in lines[1:]]
    require(len(edges) == len(set(edges)) == m, f'{path}: bad edge count')
    require(all(0 <= a < b < n for a, b in edges), f'{path}: invalid edge')
    return n, set(edges)


def cycles(n, edges):
    result = []
    for a, b, c, d in combinations(range(n), 4):
        for order in [(a, b, c, d), (a, b, d, c), (a, c, b, d)]:
            if all(tuple(sorted((order[i - 1], order[i]))) in edges for i in range(4)):
                result.append(order)
    return result


def search(binary, seed, k, target, answer):
    answer.unlink(missing_ok=True)
    output = subprocess.check_output(
        [str(binary), str(seed), str(k), str(target), str(answer)], text=True
    ).strip()
    n, edges = load(seed)
    if output.startswith('FOUND block '):
        block = tuple(map(int, output.split()[2:]))
        require(len(set(block)) == k and all(0 <= v < n for v in block), output)
        n2, new = load(answer)
        require(n2 == n and len(new) == len(edges), 'wrong witness order/size')
        require(all(set(block).intersection(e) for e in edges ^ new), 'edge outside block')
        require(len(cycles(n, new)) <= target, 'witness exceeds square budget')
        return True, {}, output
    parts = output.split()
    require(parts and parts[0] == 'EXHAUSTED' and not answer.exists(), output)
    stats = {k: int(v) for k, v in (p.split('=') for p in parts[1:])}
    require(stats['n'] == n and stats['m'] == len(edges), output)
    require(stats['blocks'] == comb(n, k) == stats['fixed_over_budget'] + stats['searched'], output)
    return False, stats, output


def brute_exists(n, edges, k, target):
    all_edges = list(combinations(range(n), 2))
    for block in combinations(range(n), k):
        free = set(block)
        variable = [e for e in all_edges if free.intersection(e)]
        fixed = edges.difference(variable)
        for selected in combinations(variable, len(edges) - len(fixed)):
            if len(cycles(n, fixed.union(selected))) <= target:
                return True
    return False


def check_tiny(binary, folder):
    rng = random.Random(20261202)
    seed = folder / 'tiny.edges'
    positive = 0
    for case in range(36):
        n, k, target = 5 + case % 2, 2 + case % 3, case % 4
        possible = list(combinations(range(n), 2))
        m = rng.randrange(len(possible) // 2, len(possible) + 1)
        edges = set(rng.sample(possible, m))
        seed.write_text(f'{n} {m}\n' + ''.join(f'{a} {b}\n' for a, b in sorted(edges)))
        found, _, _ = search(binary, seed, k, target, folder / 'witness.edges')
        expected = brute_exists(n, edges, k, target)
        require(found == expected, f'tiny case {case} disagrees with exhaustive oracle')
        positive += int(found)
    require(positive == 9, f'unexpected tiny-test positive count {positive}')
    print(f'Tiny cases: {positive} positive, {36 - positive} negative.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, help='compiled block_search executable')
    parser.add_argument('--quick', action='store_true', help='run controls and seed counts only')
    args = parser.parse_args()
    binary = args.binary.resolve()
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        check_tiny(binary, folder)
        control = ROOT / 'seeds/control38.edges'
        n, edges = load(control)
        require((n, len(edges), len(cycles(n, edges))) == (38, 118, 6), 'incorrect control')
        found, _, _ = search(binary, control, 1, 1, folder / 'witness.edges')
        require(found, 'failed to repair the positive control')
        n, repaired = load(folder / 'witness.edges')
        square = cycles(n, repaired)
        require(len(square) == 1, f'unexpected control cycle count: {square}')
        print(f'Positive control: 38 vertices, 118 edges, 6 squares -> 1: {square}.', flush=True)
        for name, (n, m, start, disqualified) in EXPECTED.items():
            seed = ROOT / 'seeds' / f'{name}.edges'
            order, edges = load(seed)
            square_list = cycles(order, edges)
            require((order, len(edges), len(square_list)) == (n, m, start), name)
            masks = [sum(1 << v for v in sq) for sq in square_list]
            fixed_over = 0
            for block in combinations(range(n), 4):
                free = sum(1 << v for v in block)
                fixed_over += sum((free & square) == 0 for square in masks) > 1
            require(fixed_over == disqualified, f'{name}: fixed count {fixed_over}')
            print(f'{name}: seed cycles {square_list}.', flush=True)
            if not args.quick:
                found, stats, output = search(binary, seed, 4, 1, folder / 'witness.edges')
                require(not found, f'{name}: unexpected witness')
                require(stats['seed_squares'] == start and stats['fixed_over_budget'] == fixed_over, output)
                print(output, flush=True)
        if not args.quick:
            print('All 347282 seed/block pairs verified.', flush=True)


if __name__ == '__main__':
    main()
