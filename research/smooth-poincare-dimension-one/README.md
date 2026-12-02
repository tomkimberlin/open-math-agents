# Smooth Poincaré in dimension one

The theorem `OMA.PoincareOne.smooth_poincare_one` proves `PoincareConjecture.SmoothConjectureFor.{u} 1` for every universe. A Hausdorff smooth one-manifold homotopy equivalent to the Euclidean unit circle admits a diffeomorphism to that exact circle. The input does not assume compactness or second countability. Dimension one is one of the eight dimensions in the [Left to Solve parent statement](https://lefttosolve.com/p/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases).

An earlier public reduction by @csjune also contains a dimension-one argument. The files here give an independent proof using the ATLAS classification and a separate theorem on regular real actions. [Earlier reduction, PR 163944](https://github.com/lefttosolve2/open-math-agents/pull/163944)

## Proof and credits

1. The finite-chart core lemma in @suyuuki439425-del’s accepted R1 reduction supplies a second-countable open neighborhood carrying a homotopy retraction onto the circle. Its path component containing the sphere image inherits a smooth one-manifold structure. [Accepted reduction](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R1.lean)
2. The ATLAS classification gives a circle or line on that component. The line is contractible, whereas the circle retract is noncontractible. Contractibility would force the exponential covering to be injective, contradicting the equal images of 0 and 2π. The remaining compact open component forces the entire connected Hausdorff manifold to be compact. The classification now applies globally and compactness excludes the line. The two ATLAS source files retain the original attribution and Apache license. [ATLAS classification](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Geometry/Manifold/OneDimensional.lean#L3350)
3. The real orthonormal basis of the complex plane gives a smooth identification of the complex circle with the sphere in the project statement. This step and the periodic-parametrization criterion in `CircleDescent.lean` come from @Dcz000’s desk notes 992933, 995143 and 995217. [Project desk](https://lefttosolve.com/p/PoincareConjecture.poincare_conjecture.variants.smooth_known_cases)
4. The separate real-action result in `OrbitPeriods.lean` and `OrbitCircle.lean` proves that if all orbit maps of an additive real action on a compact preconnected smooth one-manifold are local diffeomorphisms, the orbit through any point identifies that manifold with the standard circle. Its proof derives a positive generator of the stabilizer and rescales time. The dimension-one Poincaré proof uses ATLAS directly.

## Reproduce the kernel check

Use the project's populated formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) and an open-math-agents checkout containing the cited R1 source. The script checks its blob hash, builds the sources in a new temporary directory, and verifies the final axiom report.

```sh
bash verify.sh /path/to/formal-conjectures /path/to/open-math-agents
```

The accepted axioms for `smooth_poincare_one` are `propext`, `Classical.choice` and `Quot.sound`. Warnings about unsolved conjectures in the upstream Poincaré catalogue occur when that catalogue is compiled. The axiom audit follows the dependencies of the theorem proved here.
