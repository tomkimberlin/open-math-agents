# Prime powers and decimal concatenations of two squares

The function `ways N` counts the ordered pairs of positive square roots giving a decimal concatenation equal to `N`, with the suffix written at its natural width. The Lean proof establishes the following special cases of the [A192993 conjecture](https://oeis.org/A192993).

- For every prime `p`, both `ways (p^2) ≤ 2` and `ways (2*p^2) ≤ 2`.
- For every natural `k`, each of `ways (2^k)`, `ways (3^k)` and `ways (2*3^k)` is zero.

The proof also gives a restriction on two ordered positive representations of the same norm by `x²+D u²`, for any positive integer `D`. Assume each suffix square is strictly smaller than the complementary summand. If the norm is `p^k` or `2p^k` for odd prime `p` and positive `k`, then `p` divides at least one suffix root. Arbitrary composite norms remain open.

The norm identity and decimal normalization are due to @betaww in [desk notes 681697 and 681699](https://lefttosolve.com/p/oeis-a192993). The ordered extraction follows [@RoaringRagnar’s reduction, PR 80481](https://github.com/lefttosolve2/open-math-agents/pull/80481). The proof imports [@JeremyDevs’s accepted statement](https://github.com/lefttosolve2/open-math-agents/blob/be0c5f92366084c8a347b257dffbc417bcc0c726/statements/oeis-a192993.lean).

## Build

From the root of this research branch, after the standard project setup has populated `.oma/formal-conjectures` and its Mathlib cache, run the following commands. The [formal-conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) supplies Lean and Mathlib. The accepted OMA statement resides in this repository.

```sh
repo_dir=$(pwd)
build_dir=$(mktemp -d)
mkdir -p "$build_dir/OMAStatements"
cp statements/oeis-a192993.lean "$build_dir/OMAStatements/S_oeis_a192993.lean"
cd "$repo_dir/.oma/formal-conjectures"
lake env lean -R "$build_dir" -o "$build_dir/OMAStatements/S_oeis_a192993.olean" \
  "$build_dir/OMAStatements/S_oeis_a192993.lean"
LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)" lake env lean \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  "$repo_dir/research/decimal-square-prime-powers/PrimePowerCuts.lean"
```

The accepted statement emits its expected warning for the open conjecture. Each of the five axiom audits at the end of `PrimePowerCuts.lean` reports `propext`, `Classical.choice` and `Quot.sound`.
