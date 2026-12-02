"""Compare an independent sieve with Paolo Xausa's complete OEIS b-file."""
import argparse
import hashlib
from math import isqrt
from pathlib import Path
from urllib.request import Request, urlopen

URL = "https://oeis.org/A362527/b362527.txt"
COUNT = 10_000


def compute_terms():
    limit = 2 + COUNT * (COUNT + 1) // 2
    prime = bytearray(b"\1") * (limit + 1)
    prime[:2] = bytes(2)
    for factor in range(2, isqrt(limit) + 1):
        if prime[factor]:
            start = factor * factor
            prime[start::factor] = bytes((limit - start) // factor + 1)
    terms = [2]
    for stage in range(1, COUNT + 1):
        candidate = terms[-1] + stage
        while not prime[candidate]:
            candidate -= 1
        if candidate <= terms[-1]:
            raise ValueError(f"Stall at stage {stage}")
        terms.append(candidate)
    return terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--b-file", type=Path, help="Use a local copy of the OEIS b-file")
    args = parser.parse_args()
    if args.b_file is None:
        request = Request(URL, headers={"User-Agent": "A362527-Checker/1.0"})
        with urlopen(request, timeout=30) as response:
            source = response.read()
    else:
        source = args.b_file.read_bytes()
    pairs = []
    for line in source.decode().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            i, value = map(int, line.split())
            if i <= COUNT:
                pairs.append((i, value))
    terms = compute_terms()
    if pairs != list(enumerate(terms[:COUNT], 1)):
        raise ValueError("The computed terms disagree with the OEIS b-file")
    print("Independent sieve:", COUNT, "strict transitions.")
    print("Matched OEIS b-file rows 1 through", COUNT)
    print("b-file SHA-256:", hashlib.sha256(source).hexdigest())
    print("a(1854), a(10000), a(10001):", terms[1853], terms[9999], terms[10000])


if __name__ == "__main__":
    main()
