# A differential equation for an elliptic period

For every real parameter $m<1$, let
$$
K(m)=\int_0^{\pi/2}\frac{d\theta}{\sqrt{1-m\sin^2\theta}}.
$$
The Lean theorem `picard_fuchs` proves
$$
4m(1-m)K''(m)+4(1-2m)K'(m)-K(m)=0.
$$
The initial values are $K(0)=\pi/2$ and $K'(0)=\pi/8$. Hence $2K/\pi$ has value $1$ and derivative $1/4$ at zero. The equation also holds at zero, where its second-order coefficient vanishes. [Lean source](EllipticPeriod.lean)

The substitution $x=\sin\theta$ explains how the example fits Daniil Rudenko's question about computational uses of period geometry. It identifies the integrand with $dx/y$ on the algebraic family $y^2=(1-x^2)(1-mx^2)$. The Lean calculation starts with the trigonometric integral. The DLMF uses modulus $k$, with parameter $m=k^2$. In that notation, taking amplitude $\pi/2$ in its equation 19.4.8 gives the complete-integral equation. [Original MathOverflow question](https://mathoverflow.net/questions/332387) · [DLMF integral definition](https://dlmf.nist.gov/19.2.E4) · [DLMF complete integral](https://dlmf.nist.gov/19.2.E8) · [DLMF differential equation](https://dlmf.nist.gov/19.4.E8)

The certificate in `certificate_dt` is $\sin\theta\cos\theta/(1-m\sin^2\theta)^{3/2}$. Its negative derivative in $\theta$ equals the differential operator applied to the integrand. Evaluating at the integration endpoints gives zero. The proof justifies both parameter differentiations by bounding the continuous derivative on a compact rectangle around each $m<1$.

The file imports Mathlib and compiles under Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. From the pinned project directory, run the following command, supplying the file path. The axiom probes record their output at the end of the source. [Verified audit](check.log)

```sh
lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true /path/to/EllipticPeriod.lean
```
