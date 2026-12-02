# A periodic sieve for possible common prime terms

In the notation of the companion criterion, a common candidate at index 4ʲ requires both the Fermat number 2^(2^(4ʲ))+1 and the Mersenne number 2^(2^(4ʲ)+3)−1 to be prime. The exponent of the latter must therefore be prime. [OEIS A281312](https://oeis.org/A281312) · [OEIS A258429](https://oeis.org/A258429)

For j ≥ 2 the following congruences supply proper divisors of that exponent.

| Condition on j | Divisor of 2^(4ʲ)+3 |
| --- | ---: |
| 1 modulo 3 | 19 |
| 5 modulo 6 | 79 |
| 12 modulo 36 | 7,549 |
| 198 modulo 280 | 53,773 |

Starting from 2 and repeatedly taking the fourth power modulo d gives 2^(4ʲ) modulo d after j iterations. For each row, Lean verifies the residue −3 and verifies that the iteration returns to exactly that residue one full period later. The union occupies 1,336 distinct residues modulo 2,520, a proportion of 167/315.

The finite interval 2 ≤ j ≤ 8 is also excluded. For j = 2 and 3 the Fermat factors are Selfridge's 825753601 for F₁₆ and Gostin's 2634732075339197803231444993 for F₆₄. Lean checks the modular divisibility and properness. The periodic sieve handles j = 4, 5 and 7. At j = 8 the exponent has proper divisor 4269217. At j = 6, with E = 2⁴⁰⁹⁶+3, a base-two Fermat test certifies that E is composite. Starting at 2 and squaring 4,096 times modulo E computes 2^(2⁴⁰⁹⁶) modulo E. Multiplying by four gives 2^(E−1), whose residue differs from one. [FermatSearch factor table](https://www.fermatsearch.org/factors/faclist.php)

The conclusions apply to these residue classes and this finite interval. They leave eligible indices in other classes.

Three additional cycles on the same wheel give divisors 65539 for j ≡ 2 modulo 15, 110581 for j ≡ 32 modulo 72, and 5005261 for j ≡ 39 modulo 90. For j ≥ 3 these are proper divisors. The seven classes together occupy 1,476 of 2,520 residues, or 41/70. A further common term must therefore have j ≥ 9 in one of the other 1,044 residues.
