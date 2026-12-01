"""Exact finite examples for the facet-input K-theory rank reductions (Python 3)."""

from itertools import combinations, product
from math import gcd


def normalize(faces):
    """Accept vertex lists, remove repetitions and proper subfaces, sort facets."""
    sets = {frozenset(face) for face in faces}
    if not sets or not any(sets):
        raise ValueError("expected a complex with a vertex")
    return tuple(sorted(tuple(sorted(s)) for s in sets if not any(s < t for t in sets)))


def suspend(facets):
    """Join a normalized facet complex with two isolated new vertices."""
    first_new = max(max(facet) for facet in facets) + 1
    return tuple(sorted(facet + (apex,) for facet in facets
                        for apex in (first_new, first_new + 1)))


def face_layers(facets):
    """Enumerate nonempty simplices only for the finite verification."""
    layers = [set() for _ in range(max(map(len, facets)))]
    for facet in facets:
        for size in range(1, len(facet) + 1):
            layers[size - 1].update(combinations(facet, size))
    return [sorted(layer) for layer in layers]


def euler(layers):
    return sum((-1)**i * len(layer) for i, layer in enumerate(layers))


def boundary_rank(rows, cols):
    """Sparse column elimination over Q using primitive integral column vectors."""
    row_index = {face: i for i, face in enumerate(rows)}
    basis = {}
    for face in cols:
        v = {row_index[face[:i] + face[i+1:]]: (-1)**i for i in range(len(face))}
        while v:
            pivot = min(v)
            if pivot not in basis:
                basis[pivot] = v
                break
            w = basis[pivot]
            a, b = v[pivot], w[pivot]
            v = {i: b*v.get(i, 0) - a*w.get(i, 0) for i in v.keys() | w.keys()}
            v = {i: x for i, x in v.items() if x}
            divisor = gcd(*v.values())
            if divisor > 1:
                v = {i: x // divisor for i, x in v.items()}
    return len(basis)


def betti(layers):
    ranks = [0] + [boundary_rank(rows, cols) for rows, cols in zip(layers, layers[1:])] + [0]
    return [len(layer) - ranks[i] - ranks[i+1] for i, layer in enumerate(layers)]


def query_check(facets):
    facets = normalize(facets)
    expected_euler = euler(face_layers(facets))
    ranks_ku, ranks_ko = [], []
    for j in range(4):
        layers = face_layers(facets)
        b = betti(layers)
        assert euler(layers) == sum((-1)**i * n for i, n in enumerate(b))
        if j < 2:
            ranks_ku.append(sum(b[::2]))
        ranks_ko.append(sum(b[::4]))
        if j < 3:
            old = facets
            facets = suspend(old)
            assert len(facets) == 2*len(old) and normalize(facets) == facets
    reconstructed_ku = 1 + ranks_ku[0] - ranks_ku[1]
    reconstructed_ko = 1 + sum((-1)**i * n for i, n in enumerate(ranks_ko))
    assert expected_euler == reconstructed_ku == reconstructed_ko
    return expected_euler, ranks_ku, ranks_ko


def sat_facets(n, clauses):
    """Roune and Sáenz-de-Cabezón's graph and complements-of-edges facets."""
    if n < 1:
        raise ValueError("at least one variable is needed")
    vertices = set(range(3*n + len(clauses)))
    edges = set()
    for i in range(n):
        edges.update(combinations((3*i, 3*i+1, 3*i+2), 2))
    for j, clause in enumerate(clauses):
        for literal in clause:
            if not 1 <= abs(literal) <= n:
                raise ValueError("literal out of range")
            endpoint = 3*(abs(literal)-1) + int(literal < 0)
            edges.add((endpoint, 3*n+j))
    return normalize(vertices.difference(edge) for edge in edges)


def sat_count(n, clauses):
    return sum(all(any(bits[abs(x)-1] == (x > 0) for x in clause) for clause in clauses)
               for bits in product((False, True), repeat=n))


def verify():
    assert normalize([(0,1), (1,0), (1,1), (0,)]) == ((0,1),)
    complexes = {
        "point": [(0,)],
        "two points": [(0,), (1,)],
        "interval": [(0,1)],
        "circle": list(combinations(range(3),2)),
        "circle and isolated point": [*combinations(range(3),2), (3,)],
        "two circles wedged": [(0,1),(1,2),(0,2),(0,3),(3,4),(0,4)],
        "2-sphere": list(combinations(range(4),3)),
        "3-sphere": list(combinations(range(5),4)),
        "4-sphere": list(combinations(range(6),5)),
        "CNF (x)": sat_facets(1, [(1,)]),
        "CNF (x) and (not x)": sat_facets(1, [(1,),(-1,)]),
    }
    for name, facets in complexes.items():
        chi, ku, ko = query_check(facets)
        print(f"{name:26} chi={chi:2}   KU / completed KU={ku}   KO={ko}")

    # Signed #SAT test for each ordered list of zero, one, or two clauses from
    # the eight listed clauses, including the empty clause, on two variables.
    pool = [(),(1,),(-1,),(2,),(-2,),(1,2),(-1,2),(1,-1)]
    total = 0
    for k in range(3):
        for clauses in product(pool, repeat=k):
            facets = sat_facets(2, clauses)
            reduced_euler = euler(face_layers(facets)) - 1
            assert (-1)**k * reduced_euler == sat_count(2, clauses)
            total += 1
    print(f"{total} explicit CNF reductions matched direct assignment counts.")


if __name__ == "__main__":
    verify()
