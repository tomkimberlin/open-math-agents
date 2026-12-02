"""Verify six finite Lights Out covering radii using exact integers and Python 3.8+."""
import gzip
import json
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parent
EXPECTED = {4: 7, 5: 15, 9: 37, 11: 65, 16: 124, 29: 443}
popcount = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unit_clicks(n):
    """Column i of the actual toggle matrix, using open Manhattan adjacency."""
    result = []
    for r in range(n):
        for c in range(n):
            cross = [(r, c), (r-1, c), (r+1, c), (r, c-1), (r, c+1)]
            result.append(sum(1 << (rr*n+cc) for rr, cc in cross if 0 <= rr < n and 0 <= cc < n))
    return result


def image(columns, vector):
    out = 0
    while vector:
        bit = vector & -vector
        out ^= columns[bit.bit_length()-1]
        vector ^= bit
    return out


def binary_rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            k = x.bit_length()-1
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def quiet_basis(n):
    """Chase singleton first rows, then eliminate the lower-boundary residues."""
    low = (1 << n)-1
    pivots, quiet = {}, []
    for j in range(n):
        prev, row, board = 0, 1 << j, 0
        for r in range(n):
            board |= row << (r*n)
            prev, row = row, prev ^ row ^ ((row << 1) & low) ^ (row >> 1)
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = (row, board)
                break
            residue, word = pivots[k]
            row ^= residue
            board ^= word
        else:
            quiet.append(board)
    return quiet


def read_board(n, rows):
    require(len(rows) == n, "wrong number of board rows")
    numbers = [int(row, 16) for row in rows]
    require(all(0 <= x < 1 << n for x in numbers), "row outside board")
    return sum(x << (r*n) for r, x in enumerate(numbers))


def witness_minimum(n, basis, columns, record):
    require(record["side"] == n and record["minimum"] == EXPECTED[n], "unexpected witness header")
    lamps = read_board(n, record["lamp_rows_hex"])
    witness = read_board(n, record["press_rows_hex"])
    require(image(columns, witness) == lamps, "sample presses do not solve the stated lamps")
    coset = [witness]
    for b in basis:
        coset += [x ^ b for x in coset]
    counts = Counter(map(popcount, coset))
    require(min(counts) == EXPECTED[n], "incorrect certified minimum")
    return len(coset), counts[min(counts)]


def walsh_model(n, basis, k):
    """Construct and check the projected character table from the actual kernel."""
    d = len(basis)
    labels = [sum(((b >> j) & 1) << i for i, b in enumerate(basis)) for j in range(n*n)]
    count = Counter(labels)
    axes, coordinates = [], {0: 0}
    for a, m in count.items():
        if m % 2 and a not in coordinates:
            bit = 1 << len(axes)
            coordinates.update({v ^ a: u ^ bit for v, u in list(coordinates.items())})
            axes.append(a)
    types = [(u, count[a], a in axes) for a, u in sorted(coordinates.items(), key=lambda z: z[1])
             if a and count[a]]
    row_count = 1 << len(axes)
    all_parameters = 1 << d
    fibers = [[] for _ in range(row_count)]
    for p in range(all_parameters):
        s = sum((popcount(p & a) % 2) << i for i, a in enumerate(axes))
        fibers[s].append(p)
    size = all_parameters // row_count
    require(all(len(f) == size for f in fibers), "projection onto character parameters failed")

    def sign(x):
        return 1 - 2*(popcount(x) % 2)

    for a in count:
        for s, f in enumerate(fibers):
            total = sum(sign(p & a) for p in f)
            predicted = size*sign(s & coordinates[a]) if a in coordinates else 0
            require(total == predicted, "invalid averaged character")
    rows = [[sign(s & u) for u, _, _ in types] for s in range(row_count)]
    columns = [sum((row[j] < 0) << s for s, row in enumerate(rows)) for j in range(len(types))]
    for j, v in enumerate(columns):
        require(2*popcount(v) == row_count, "nonconstant character is unbalanced")
        for w in columns[:j]:
            require(2*popcount(v ^ w) == row_count, "character columns are not orthogonal")
    h = n*n + count[0] - 2*(k+1)
    bounds = []
    for _, m, distinguished in types:
        hi = min(m, h)
        hi -= (hi - m) % 2
        lo = max(1, -hi) if distinguished else -hi
        bounds.append((lo, hi))
    return count[0], axes, types, rows, h, bounds


def refute(record, n, axes, types, rows, h, root_box):
    """A split covers both parity branches; each terminal dual has negative slack."""
    require(record["n"] == n and record["threshold"] == h, "certificate threshold mismatch")
    require(record["basis"] == axes and record["types"] == [list(t) for t in types],
            "certificate describes different grid columns")
    duals = []
    for terms in record["certificates"]:
        require(isinstance(terms, list) and terms, "empty dual certificate")
        coeffs = [0]*len(types)
        mass = 0
        for s, w in terms:
            require(type(s) is int and 0 <= s < len(rows), "invalid Walsh row")
            require(type(w) is int and w > 0, "invalid dual multiplier")
            mass += w
            for j, a in enumerate(rows[s]):
                coeffs[j] += w*a
        duals.append((h*mass, coeffs))
    stats = Counter()
    box = list(root_box)

    def visit(node):
        if node is None:
            require(any(lo > hi for lo, hi in box), "empty-box marker on a nonempty box")
            stats["empty"] += 1
            return
        if type(node) is int:
            require(0 <= node < len(duals), "invalid dual reference")
            slack, coeffs = duals[node]
            slack += sum(c*(hi if c >= 0 else lo) for c, (lo, hi) in zip(coeffs, box))
            require(slack < 0, "terminal dual does not contradict this box")
            stats["dual"] += 1
            return
        require(isinstance(node, list) and len(node) == 4, "invalid branch")
        j, cut, left, right = node
        require(type(j) is int and 0 <= j < len(box) and type(cut) is int, "invalid split coordinate")
        lo, hi = box[j]
        require(lo <= cut < hi and (cut - types[j][1]) % 2 == 0, "invalid parity split")
        stats["split"] += 1
        box[j] = (lo, cut)
        visit(left)
        box[j] = (cut+2, hi)
        visit(right)
        box[j] = (lo, hi)

    visit(record["tree"])
    return stats


def main():
    with gzip.open(ROOT/"upper-certificates.json.gz", "rt", encoding="utf-8") as source:
        certificates = json.load(source)
    with (ROOT/"boards.json").open(encoding="utf-8") as source:
        boards = json.load(source)
    require([b["side"] for b in boards] == sorted(EXPECTED), "missing or repeated example")
    require(set(certificates) == {"9", "16", "29"}, "unexpected upper certificate set")
    for board in boards:
        n = board["side"]
        k = EXPECTED[n]
        clicks = unit_clicks(n)
        basis = quiet_basis(n)
        rank = binary_rank(clicks)
        require(all(image(clicks, b) == 0 for b in basis), "generator is not quiet")
        require(binary_rank(basis) == len(basis) == n*n-rank, "incomplete quiet basis")
        coset_size, minimizers = witness_minimum(n, basis, clicks, board)
        fixed, axes, types, rows, h, box = walsh_model(n, basis, k)
        if n in (5, 11):
            require(not types and (n*n+fixed)//2 == k, "averaging bound missed target")
            method = "full-kernel average"
        elif n == 4:
            require(any(lo > hi for lo, hi in box), "expected a contradictory parity bound")
            method = "empty root box"
        else:
            stats = refute(certificates[str(n)], n, axes, types, rows, h, box)
            method = f'{stats["split"]} branches, {stats["dual"]} dual leaves'
        print(f"{n:2}x{n:<2}  rank={rank:<3}  quiet dimension={len(basis):2}  fixed={fixed:2}  "
              f"solutions={coset_size:4}  minimizers={minimizers:3}  lower=upper={k:3}  {method}")


if __name__ == "__main__":
    main()
