"""Count four-cycles created by inserting each missing edge of each extremal graph.

Download the H = {C4} census and its index from Brendan McKay's data page.

    https://users.cecs.anu.edu.au/~bdm/data/extremal.html
    https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_all.tar.gz

Run from that directory with Python 3.9 or later.

    python3 check_census.py c4_all.tar.gz extremal.html

The archive used in December 2026 has SHA-256
33949dfb39db6cdab417aca744a1ffc39ea3f36cdb78fcf2faddda644d67ea0a.
Output uses 1-based file numbering and 0-based vertex labels. For a complete
census, a minimum of 1 is equivalent to an ex(n,C4)+1-edge graph with exactly
one square. A larger insertion minimum gives an upper bound on the unrestricted
minimum, since squares can be edge-disjoint. Censuses marked 'some' establish
witnesses and retain the exact extremal number. Entries with unresolved
extremal number ('maybe') are skipped.
"""
import argparse
from dataclasses import dataclass
from itertools import combinations
from math import comb
from pathlib import Path
import re
import tarfile


@dataclass(frozen=True)
class Row:
    vertices: int
    edges: int
    graphs: int
    complete: bool
    minimum: int
    file_index: int
    missing_edge: tuple


def decode_sparse6(data):
    data = data.strip().removeprefix(b">>sparse6<<")
    assert data.startswith(b":") and 1 <= data[1] - 63 <= 62
    n = data[1] - 63
    width = (n - 1).bit_length()
    bits = "".join(f"{byte - 63:06b}" for byte in data[2:])
    vertex = 0
    neighbors = [set() for _ in range(n)]
    for start in range(0, len(bits) - width, width + 1):
        vertex += int(bits[start])
        other = int(bits[start + 1:start + width + 1], 2)
        if max(vertex, other) >= n:
            break
        if other > vertex:
            vertex = other
        else:
            assert other != vertex and other not in neighbors[vertex]
            neighbors[vertex].add(other)
            neighbors[other].add(vertex)
    return neighbors


def count_squares(neighbors):
    """Each square has exactly two unordered pairs of opposite vertices."""
    opposite_pairs = sum(
        comb(len(neighbors[x] & neighbors[y]), 2)
        for x, y in combinations(range(len(neighbors)), 2)
    )
    assert opposite_pairs % 2 == 0
    return opposite_pairs // 2


def scan_census(archive_path, index_path):
    page = index_path.read_text()
    rows = []
    with tarfile.open(archive_path, "r:gz") as archive:
        for entry in archive:
            match = re.fullmatch(r"c4_n(\d+)e(\d+)(\.some)?\.s6", entry.name)
            if match is None:
                continue
            n, m = map(int, match.groups()[:2])
            count = re.search(re.escape(entry.name) + r'">(?:&ge;)?(\d+)</a>', page)
            assert count is not None
            lines = [
                line for line in archive.extractfile(entry).read().splitlines()
                if line and line != b">>sparse6<<"
            ]
            assert len(lines) == int(count.group(1))

            best = None
            for file_index, line in enumerate(lines, 1):
                neighbors = decode_sparse6(line)
                assert len(neighbors) == n and sum(map(len, neighbors)) == 2 * m
                assert count_squares(neighbors) == 0
                for x, y in combinations(range(n), 2):
                    if y in neighbors[x]:
                        continue
                    # The new edge closes one square for each old 3-edge path.
                    paths = sum(len(neighbors[b] & neighbors[y]) for b in neighbors[x])
                    assert paths >= 1
                    if best is None or paths < best[0]:
                        neighbors[x].add(y)
                        neighbors[y].add(x)
                        assert count_squares(neighbors) == paths
                        neighbors[x].remove(y)
                        neighbors[y].remove(x)
                        best = paths, file_index, (x, y)
            assert best is not None
            rows.append(Row(n, m, len(lines), match.group(3) is None, *best))
    return sorted(rows, key=lambda row: row.vertices)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("index", type=Path)
    args = parser.parse_args()
    print("n  ex(n,C4)  graphs  complete  minimum  file index  added edge")
    for row in scan_census(args.archive, args.index):
        print(row.vertices, row.edges, row.graphs, row.complete, row.minimum,
              row.file_index, row.missing_edge)
