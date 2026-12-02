# Character torus bundles on the regular locus of an SYZ fibration

Given the integral homology lattice bundle of a regular family of tori, its rank-one unitary character tori form a locally trivial topological group bundle over the same base. The construction works for any finite rank n. For n = 3 it gives the regular topological dual-fibre construction in the original threefold picture. Strominger, Yau and Zaslow describe the flat-connection moduli of a supersymmetric cycle, and Auroux writes the regular dual fibre explicitly in terms of unitary characters of the fundamental group. On a torus the integral fundamental group is a free abelian lattice. [Strominger, Yau and Zaslow, *Mirror Symmetry is T-Duality*](https://arxiv.org/abs/hep-th/9606040) · [Auroux, *Mirror Symmetry*, lecture 21, §1](https://ocw.mit.edu/courses/18-969-topics-in-geometry-mirror-symmetry-spring-2009/03454e686431855598c644d90cfbd0eb_MIT18_969s09_lec21.pdf)

The Lean input is a Mathlib fibre bundle atlas modelled on the discrete lattice ℤⁿ and integral linear isomorphisms agreeing with its actual chart changes on overlaps. The file proves local constancy of these integral matrices from the bundle's continuity axiom, testing a finite generating set. The output is a Mathlib `FiberBundleCore` whose coordinate tori are (ℝ/ℤ)ⁿ. All transition functions are continuous additive group isomorphisms. A lattice transition A acts on the torus by its inverse transpose, because transported characters precompose with A⁻¹. Chart changes preserve the circle-valued evaluation pairing. Evaluation gives a continuous map on the fibre product of the two total spaces. The trivial character gives a continuous global section.

| Lean declaration in `SYZRegularTorus` | Content |
| --- | --- |
| `characterTorus` | Continuous additive isomorphism from continuous lattice characters with compact-open topology to the product torus |
| `dualTransition_apply`, `dualTransition_trans` | Inverse-transpose coordinate formula and composition law |
| `IntegralAtlas.change_locally_constant` | Local constancy derived for each lattice transition on its open overlap |
| `IntegralAtlas.dualBundle` | Construction of the dual torus bundle from an integral lattice atlas |
| `IntegralAtlas.coordChange_pairing`, `IntegralAtlas.continuous_pairing` | Evaluation is independent of the chart and continuous on the fibre product |
| `IntegralAtlas.continuous_zero_section` | The trivial-character section is continuous |

The companion `TorusLoops.lean` computes the ordinary based fundamental group of the standard torus via the universal covering ℝ → ℝ/ℤ and the product formula for based loops. Its `unitaryLoopCharacters` gives the explicit group isomorphism Hom(π₁((ℝ/ℤ)ⁿ,0), U(1)) ≃ U(1)ⁿ. Here U(1) is Mathlib's group of unit complex numbers. `characterTorus` in the first file supplies the associated topology in integral lattice coordinates.

The geometric input still required for the full catalogue problem includes constructing a special Lagrangian torus fibration, identifying its integral homology system, extending over singular fibres, and specifying holomorphic-disc corrections. The cited problem source discusses possible formulations over the singular locus and in degenerating families. This file establishes the regular-locus character construction conditional on the lattice bundle. The earlier contribution by @flash631 on this problem treated a corrected transition and equality of potentials in an explicit Auroux example. [Problem source](https://en.wikipedia.org/wiki/SYZ_conjecture#Mathematical_statement) · [Left to Solve problem](https://lefttosolve.com/p/wpc-syz-conjecture)

## Reproduce

Use the project's pinned Lean 4.33.1 and Mathlib in the formal-conjectures checkout. Run `lake env lean /absolute/path/to/RegularTorus.lean`. To compile both files side by side, set `syz_dir` to their absolute directory, then run the following commands from the pinned checkout.

```sh
lake env lean --root="$syz_dir" -o "$syz_dir/RegularTorus.olean" "$syz_dir/RegularTorus.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$1/TorusLoops.lean"' sh "$syz_dir"
```

To inspect the axioms, append a `#print axioms` command for any declaration in the table to a copy of the file and run the same command on the copy.

Run `bash verify.sh /path/to/formal-conjectures` for a fresh pinned build of both modules and all sixteen axiom checks.
