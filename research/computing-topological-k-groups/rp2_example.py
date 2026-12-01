"""Verify the two Smith forms for the six-vertex triangulation of RP², with Python 3."""
from itertools import combinations
from math import gcd

# SageMath's RealProjectivePlane() triangulation, using its vertex labels.
FACETS = [(0, 1, 2), (0, 2, 3), (0, 1, 5), (0, 4, 5), (0, 3, 4),
          (1, 2, 4), (1, 3, 4), (1, 3, 5), (2, 3, 5), (2, 4, 5)]


def faces(size):
    return sorted({face for facet in FACETS for face in combinations(facet, size)})


def coboundary(lower, upper):
    indices = {face: index for index, face in enumerate(lower)}
    matrix = []
    for simplex in upper:
        row = [0] * len(lower)
        for i in range(len(simplex)):
            row[indices[simplex[:i] + simplex[i + 1:]]] = (-1) ** i
        matrix.append(row)
    return matrix


def example_smith(matrix):
    """Split off unit pivots; the remaining matrix in this example is zero or one row."""
    a = [row[:] for row in matrix]
    diagonal = []
    while a and a[0]:
        pivot = next(((i, j) for i, row in enumerate(a) for j, value in enumerate(row)
                      if abs(value) == 1), None)
        if pivot is None:
            if not any(any(row) for row in a):
                break
            if len(a) != 1:
                raise ValueError('This example uses a single-row residual Smith form')
            diagonal.append(gcd(*a[0]))
            break
        i, j = pivot
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        if a[0][0] == -1:
            a[0] = [-value for value in a[0]]
        # Clear the first column by integral row operations. Since its pivot is 1,
        # subsequent column operations clear the rest of its row without changing the residual.
        first = a[0]
        a = [[value - row[0] * top for value, top in zip(row[1:], first[1:])]
             for row in a[1:]]
        diagonal.append(1)
    return diagonal


def main():
    vertices, edges, triangles = (faces(n) for n in (1, 2, 3))
    d0, d1 = coboundary(vertices, edges), coboundary(edges, triangles)
    assert all(sum(x * y for x, y in zip(row, col)) == 0 for row in d1 for col in zip(*d0))
    smith0, smith1 = example_smith(d0), example_smith(d1)
    sizes = tuple(map(len, (vertices, edges, triangles)))
    assert sizes == (6, 15, 10)
    assert smith0 == [1] * 5
    assert smith1 == [1] * 9 + [2]
    print('Vertices, edges, triangles:', sizes)
    print('Nonzero Smith entries of δ⁰:', smith0)
    print('Nonzero Smith entries of δ¹:', smith1)
    for i, size in enumerate(sizes):
        incoming, outgoing = [[], smith0, smith1, []][i:i + 2]
        print(f'H^{i} free rank {size - len(incoming) - len(outgoing)}, '
              f'finite cyclic orders {[t for t in incoming if t > 1]}')


if __name__ == '__main__':
    main()
