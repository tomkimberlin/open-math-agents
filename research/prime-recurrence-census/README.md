# A362527 finite checker

Lean verifies unconditionally that a(n) < a(n+1) at all stages 1 ≤ n ≤ 1,853. Using the published prime-gap census as an explicit assumption extends the check to 16,248,076,810. The all-stage statement remains unresolved by these results.

For the official recurrence, the first 10,000 terms from an independent Eratosthenes sieve match all 10,000 rows in Paolo Xausa's OEIS b-file. All 10,000 transitions starting at stages 1 through 10,000 are strict. The last three quantities checked were a(1854) = 1,699,651, a(10000) = 49,866,307 and a(10001) = 49,876,297. [OEIS b-file](https://oeis.org/A362527/b362527.txt) · [OEIS entry source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A362/A362527.seq)

The prime at stage 7 is 19, the eighth prime. Torelli's Theorem 2 bounds the gap after the kth prime by k, whereas the stage allows a gap of at most 7. That cited result alone supplies the wrong bound here. The accepted statement correctly encodes the original recurrence. The numerical calculations concern finite ranges. [Torelli, p. 114](https://www.numdam.org/item/10.1051/ita:2006017.pdf#page=8) · [MathOverflow answer citing bounds by prime rank](https://mathoverflow.net/a/497678)

The two most recent numerical ranges follow from the reported exhaustive prime-gap census. Each range is conditional in Lean on the corresponding finite census of consecutive prime pairs.

| Census upper limit | Maximum gap | Strict transitions at stages 1 through |
| --- | ---: | ---: |
| 10²⁰ | 1,724 | 14,142,135,624 |
| 1.32 × 10²⁰ | 1,854 | 16,248,076,810 |

The community project's chronology records the May 8, 2026 completion through 10²⁰. The record table gives the first gap of width 1,724 after 68,068,810,283,234,182,907, the first gap of width 1,854 after 101,412,319,996,363,309,069, and exhaustive coverage through 1.32 × 10²⁰. [Prime Gap Search coverage](https://primegap-list-project.github.io/fully-analyzed/) · [Record gaps, last rows and coverage](https://pzktupel.de/RecordGaps/GAP01.php)

The transition index n is also the permitted distance to the next prime. If the prime at stage n is below the applicable census ceiling and n is at least the maximum gap, a larger prime is in reach. For n ≥ 2 all terms are odd, so the sum of any two consecutive increments is even and at most 2n. This gives 2a(n) + 2n ≤ n² + 7. To handle either endpoint convention for the census, explicit Lucas certificates prove primality of 99,999,999,999,999,946,243 and 131,999,999,999,998,365,821. The quadratic estimate puts the stage prime below the corresponding certified prime, even at the last claimed stage. Its successor therefore lies inside the measured range.

Pending Left to Solve R2 already covers the necessary record-gap condition, departure from a plateau at the immediate successor, and the odd-index parity estimate. Pending R3 includes a verified 256-step prefix. [R2](https://github.com/lefttosolve2/open-math-agents/pull/113046) · [R3](https://github.com/lefttosolve2/open-math-agents/pull/179617)


## Modules and source credits

| Module | Checked result |
| --- | --- |
| `BoundedPrime.lean` | A primality test by a single gcd against 1400!, certified for integers between 1400 and 1401². Outside this range the checker uses Mathlib's primality decision. |
| `FiniteCensus.lean` | A proposed next term is prime, within budget, and maximal if every larger candidate through the cutoff is composite. Concatenation preserves a certified sequence segment. |
| `Parity.lean` | The paired increment bound a(n+2) ≤ a(n) + 2n for n ≥ 2, the quadratic upper bound, and its application to finite gap limits. |
| `Anchors.lean` | Lucas certificates for the two interior primes used below the census endpoints. |
| `CertifiedPrefix.lean` | `strict_prefix` proves all 1,853 initial transitions directly, including the final term a(1854) = 1,699,651 inside the certificate. |
| `ClosedGaps.lean` | `verified_range_10pow20` and `verified_range_132` use only a finite bound on gaps whose two prime endpoints are within the reported search. |

The OEIS sequence is due to Ya-Ping Lu. Charles R. Greathouse IV supplied the earlier finite assessment, Mauro Torelli supplied the prime-rank comment, and Paolo Xausa supplied the published b-file. Sudharsan Rajendiran formalized the Left to Solve recurrence. The accepted reduction by @GoodBadBitcoin supplies its recurrence, primality, and elementary size lemmas. [OEIS](https://oeis.org/A362527) · [Accepted statement](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/statements/oeis-a362527.lean) · [Accepted R1](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/oeis-a362527.R1.lean)

The Lucas certificate verifier in `Anchors.lean` reuses the repeated-squaring and factor-list helpers from the accepted Left to Solve reduction for Math Stack Exchange 4756846. The two numerical certificates were generated for these census endpoints. The vendored upstream sources and the reused code are covered by the upstream Apache 2.0 license included at `upstream/LICENSE`. [Lucas verifier source](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/mse-4756846.R1.lean)

## Replay

With Git, Bash, Python 3 and the Lean Elan toolchain manager available, run the following commands from this directory. The Formal Conjectures checkout supplies the exact Lean toolchain and Mathlib revision used by the project.

```sh
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
./replay.sh formal-conjectures
```

The script checks the vendored Git blob identifiers for the original statement and reduction, uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, compiles the eight modules in a fresh temporary directory, then checks the twelve printed axiom lists. The conjecture in the original statement file is open. The contributed theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The final Python check downloads Xausa's b-file and recomputes the first 10,000 transitions. To use a saved copy, pass its path as the second argument to `replay.sh` or use `python3 verify.py --b-file /path/to/b362527.txt`. The downloaded b-file is identified by its SHA-256 digest in the [complete verification log](replay.log).
