# Computing the normalized elliptic integral

For each real parameter $|m|<1$, Lean proves the following expansion of the integral defined in the accompanying period file. Write $c_n=\binom{2n}{n}/4^n$. Then
$$
Y(m)=\frac{2K(m)}{\pi}=\sum_{n=0}^{\infty} c_n^2m^n.
$$
Mathlib's real binomial series gives the pointwise expansion of the integrand. The bound $|m|^n$ justifies integrating term by term. The recurrence for even sine moments gives the second factor $c_n$. The result is the classical hypergeometric expansion in DLMF 19.5.1, with $m=k^2$ in the DLMF notation. [Lean series proof](EllipticSeries.lean) · [DLMF 19.5.1](https://dlmf.nist.gov/19.5.E1)

The function `partialQ` computes the first $N$ terms over exact rationals. The certificate bounds the absolute error by $c_N^2 |m|^N/(1-|m|)$. Four terms at $m=1/4$ approximate $Y(1/4)$ by $17577/16384$ with absolute error at most $1225/3145728$. [Checked axioms](EllipticSeries.audit.txt)

To replay from the pinned Formal Conjectures project, set `src` to the absolute directory containing the two Lean files. Run the following commands with the project toolchain active.

```sh
out=$(mktemp -d)
compiler=$(lake env which lean)
project_lean_path=$(lake env printenv LEAN_PATH)
cd "$src"
export LEAN_PATH="$out:$project_lean_path"
"$compiler" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R . -o "$out/EllipticPeriod.olean" EllipticPeriod.lean
"$compiler" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R . EllipticSeries.lean
```
