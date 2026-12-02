"""Enumerate every cyclic translate, retaining the original offset indices."""
from collections import Counter
from math import isqrt


def prime_table(count):
    stop = 2
    while True:
        primality = bytearray(b"\x01") * (stop + 1)
        primality[:2] = b"\x00\x00"
        for p in range(2, isqrt(stop) + 1):
            if primality[p]:
                start = p * p
                primality[start::p] = bytes((stop - start) // p + 1)
        primes = [k for k in range(2, stop + 1) if primality[k]]
        if len(primes) >= count:
            return primes, primality
        stop *= 2


def phases(n):
    m = 4 * n
    primes, primality = prime_table(5 * n)
    offsets = [primes[t - 1] - t for t in range(1, n) if primes[t - 1] - t <= m]
    good = {p for p in range(n + 1, 5 * n + 1) if primality[p] and primality[primes[p - 1] - p + 1]}
    weights = Counter((p - n - d) % m for d in offsets for p in good)
    scores = [weights[s] for s in range(m)]
    # Independent implementation by translating each indexed offset.
    assert scores == [sum(n + 1 + (s + d - 1) % m in good for d in offsets) for s in range(m)]
    product = len(offsets) * len(good)
    energy = sum(w * w for w in scores)
    bad = [(s, w) for s, w in enumerate(scores) if 4 * m * w < product]
    variance = sum((m * w - product) ** 2 for w in scores)
    assert sum(scores) == product
    assert variance == m * m * energy - m * product * product
    assert 9 * product * product * len(bad) <= 16 * variance
    return len(offsets), len(good), scores[0], energy, bad


if __name__ == "__main__":
    for n, counts in [(61, (60, 17, 6, 4930)), (226, (180, 36, 2, 51294))]:
        *values, bad = phases(n)
        assert tuple(values) == counts
        print(f"n={n} D,G,W0,E={tuple(values)}. Failing (phase,count) pairs: {bad}")
