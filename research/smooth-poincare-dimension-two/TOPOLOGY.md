# The topological Poincaré theorem for surfaces in Lean 4.33.1

The entry point `OMA.SurfaceExclusions.topologicalPoincareTwo` has type `PoincareConjecture.ConjectureFor 2`. It proves that a Hausdorff surface with charts in the plane and a homotopy equivalence to the standard unit two-sphere is homeomorphic to that sphere. The theorem uses the exact Formal Conjectures universe `Type`. The intermediate theorem `OMA.SurfaceExclusions.simplyConnectedSurface` proves the compact simply connected surface-recognition step. The statements and proofs concern homeomorphisms. The smooth upgrade requires its own theorem.

The package assembles the [SF Lean classification of compact surfaces](https://github.com/mccorvie/classification-of-surfaces/tree/e3c7230fe78d7b056a415d9ecae6f77887046b32) with the [Left to Solve dimension-two reductions and accepted proofs](https://lefttosolve.com/p/PoincareConjecture.poincare_conjecture.variants.dimension_two). Its additional proof in `src/ClassificationAdapter.lean` identifies the SF classifier's two polygon relation types with the corresponding presentations in the Left to Solve reduction. The relation equivalences are adapted from the proof by theopavlove using deepqntm's work. The assembly reuses the existing homology, loop obstruction, disc obstruction, and sphere simple-connectedness proofs.

## Reproduce the build

Use the [Formal Conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). It pins Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). With its normal dependencies installed, run the following from the root of that checkout. Substitute the absolute path to this package's build script.

```sh
lake build FormalConjecturesUtil
lake env python3 /path/to/topological-package/build.py --jobs 3
```

The Python script uses the standard library. It verifies the two repository revisions, Lean version, and SHA-256 digest of each input. It compiles the 136 source modules under `src/` with the checkout's existing libraries. It writes artifacts and compiler output to `build/` and `logs/` in this package. Set `--jobs 1` for a serial build. To repeat the final audit in an already built copy, run the same command.

The SF source graph has 124 modules with one public root, `ClassificationOfSurfaces.EvalStatement`. Its classification theorem includes surfaces with boundary. In the closed simply connected case the OMA loop obstructions exclude positive genus and at least two holes. The plane atlas excludes the remaining one-hole disk. Sphere homology and noncompact surface top-homology vanishing then supply compactness from the given homotopy equivalence.

After compilation, the script checks the four named axiom reports. The two terminal reports read

```text
'OMA.SurfaceExclusions.simplyConnectedSurface' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.SurfaceExclusions.topologicalPoincareTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The copied Formal Conjectures file contains its original admitted benchmark declarations. The axiom reports verify that neither proved theorem depends on those admissions.

## Sources and modifications

- The SF Lean team supplied the proof of the compact-surface classification theorem, together with its triangulation and polygon normalization. Source files retain their original author and license headers, including Steven Sivek and Kai Lam's contributions to invariance of domain. The upstream classifier passed its [public Lean Eval comparison](https://github.com/mccorvie/classification-of-surfaces/actions/runs/33201069508).
- Ziyang Qin and the DifferentialGeometry contributors adapted the source modules listed in `verification/qinz-module-list.txt` at [2472d659](https://github.com/qinz1yang/differential-geometry/tree/2472d65964874bee4924b11886ff451fa8b02c2b/DifferentialGeometry/External/ClassificationOfSurfaces). Those adaptations are used with the original SF import names. See the notice and modification record under `attribution/`.
- **dk8827**’s [R1 reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1726) uses nonzero second homology of the sphere and vanishing top homology of noncompact surfaces. The corresponding [sphere calculation](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5335) and [noncompact vanishing result](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/5465) are credited to **marcusbuffett**. They use the [PoincareLib development](https://github.com/LehengChen/PoincareConjecture/tree/60de1a94ca7038d04ed123b490a3229f8aa5fa75) as adapted in the two frenzymath revisions cited in the original files. The [sphere simple-connectedness proof](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1958) is credited to **dk8827**.
- **deepqntm**’s [R4 reduction](https://github.com/lefttosolve2/open-math-agents/pull/14010) connects the polygon classifier to sphere recognition. It includes the half-plane atlas construction credited to **ryansolves**. The [loop-exclusion proof](https://github.com/lefttosolve2/open-math-agents/pull/111535) is credited to **theopavlove** and uses the [positive-genus results of deepqntm](https://github.com/lefttosolve2/open-math-agents/pull/13893). The [disk exclusion](https://github.com/lefttosolve2/open-math-agents/pull/39822) is credited to **Mapika**.
- The `manifest.json` file records the exact upstream file URL and SHA-256 for every copied upstream source, the final SHA-256 of all 136 inputs, the local import graph, and the compiler options. The original SF sources were checked against the Git blobs of commit e3c7230fe78d7b056a415d9ecae6f77887046b32. The OMA checkout was 3e75fae8411eb591585063c34d4fb4ec5b1dbcbe. Most editor changes address tactic elaboration at the new Mathlib pin. The OMA adaptations provide unique theorem and support namespaces and import one shared copy of the polygon definitions.
- `verification/sf-port.patch` applies from the root of the original SF checkout with `git apply`. `verification/oma-port.patch` applies to copies of the original OMA files placed at their corresponding module paths in `src/` as recorded by the manifest. The patched sources are already included. No source patches or external downloads are performed by the build script.

Original work retains its respective copyright notices. The included licenses use Apache 2.0.

The public namespace of the SF project becomes `OMAImportedSF` in this combined-build edition. This keeps its geometry declarations distinct from those in the smooth library. The Lean import paths stay identical. After the compiler port patches, apply `verification/namespace-isolation.patch` from the prepared source root.
