# The smooth three-dimensional Poincaré adapter

A Hausdorff smooth three-manifold homotopy equivalent to the standard three-sphere is diffeomorphic to it. The Formal Conjectures statement allows the manifold to live in any universe and does not assume compactness, connectedness, second countability, or simple connectivity. [Pinned Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/Poincare.lean#L81)

The **locally checked theorem** is `OMA.PoincareAssembly.smooth_three_of_compact_recognition`. It proves the preceding conclusion from the smooth classification of compact, connected, simply connected, Hausdorff three-manifolds in universe zero. The adapter derives compactness from the homotopy equivalence using the merged compactness step, transfers simple connectivity across that equivalence, and transports smooth charts through a small model. Its axiom audit returns exactly `propext`, `Classical.choice`, and `Quot.sound`. [Conditional adapter](ThreeTransfer.lean) · [Universe transport](SurfaceTransfer.lean) · [Checked signature and audit](conditional-audit.txt)

**Direct theorem status, 2 December 2026.** DifferentialGeometry release `v0.1.3` declares compact smooth three-sphere recognition with the same sphere, smooth structure, and manifold hypotheses. The one-application adapter `smooth_poincare_three` uses this theorem. The release build passed the analytic dependency described below and was still working through the remaining imports when this record was prepared. The recorded endpoint result is the conditional theorem above. [Direct adapter](SmoothPoincareThree.lean) · [Release endgame, line 103](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean#L103)

## Geometry source revision

The three-dimensional replay uses the authors' tagged development preview. Its source commit is `7a48598d35109aa99d1cc678e2724c213cdf4ff3`, its compiler is Lean 4.33.1, and its Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. The full endgame source has SHA-256 `aaeb0b9286abf1a79a52eef01891355a126f316c33aa96e9b9d3feafc96775b7`. [Authors' release](https://github.com/qinz1yang/differential-geometry/releases/tag/v0.1.3) · [Source and build-input digests](pins.json)

The initial replay used the later commit `2472d65964874bee4924b11886ff451fa8b02c2b`. In its version of `ReverseZerothOrderBound.lean`, Lean rejected a namespace and an extra measurability argument to Mathlib's `eLpNorm_eq_lintegral_rpow_enorm_toReal`. The release calls this lemma with the two hypotheses expected by the pinned Mathlib. The release build compiled the analytic dependency, and its norm-comparison corollary passed the kernel axiom audit. The endgame declaration, Lake options, toolchain, and dependency manifest have identical bytes in both commits. Of the three changed Lean files, only this analytic file occurs among the endgame's 11,349 geometry imports including the endgame itself. [Upstream changes](https://github.com/qinz1yang/differential-geometry/compare/7a48598d35109aa99d1cc678e2724c213cdf4ff3...2472d65964874bee4924b11886ff451fa8b02c2b) · [Release analytic dependency](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Analysis/Sobolev/Tensor/PartitionOfUnity/ReverseZerothOrderBound.lean) · [Dependency signature and audit](release-bound-audit.txt)

To verify the release sources without compiling Lean, run the following. It checks the toolchain, Lake configuration, manifest, both selected source files, and the checked sum over the local-import closure. The closure SHA-256 hashes the sorted lines `git-blob-id␠␠repository-path` including their trailing newlines. Supply `--geometry /path/to/pinned/differential-geometry` to reuse a clean release checkout. [Verification script](verify.py)

```sh
python3 verify.py --work ./replay --check-geometry-pin
```

To reproduce the analytic audit separately, run these commands from the pinned geometry checkout.

```sh
lake build +DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.ReverseZerothOrderBound:olean
lake env lean /path/to/ReleaseBoundAudit.lean
```

## Reproduce

Run with Python 3.9 or later, Git and Elan/Lake. The following command fetches the pinned Formal Conjectures checkout and only the required desk proof sources, builds the standard dependencies if needed, then compiles all four desk inputs and the local adapters from source in a fresh output directory. It prints the checked signature and independently runs `#print axioms`. Every invocation creates a new directory for its proof objects. [Source pins and SHA-256 digests](pins.json)

```sh
python3 verify.py --work ./replay
```

To reuse existing inputs, add `--formal-conjectures /path/to/clean/pinned/formal-conjectures --oma /path/to/open-math-agents`. The supplied desk repository can be on any branch containing the pinned commit. For the recorded run a pristine, detached Formal Conjectures checkout reused the installed Mathlib and Formal Conjectures utility caches. The original target and the four desk sources were extracted from their pinned commits and recompiled, including timlantin's compactness proof.

With an existing geometry build, use the next command. The supplied object directory must contain `DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.olean` and the rest of the endpoint's imports produced from the pinned checkout. The script checks the source revision, selected file digests, local-import closure signature, compiler pin, and Mathlib revision. The caller supplies the built object tree. This route checks the upstream recognition signature and axioms, then the direct adapter and its axioms.

```sh
python3 verify.py --work ./replay \
  --geometry /path/to/pinned/differential-geometry \
  --geometry-oleans /path/to/geometry/oleans
```

For a full independent source build, use `python3 verify.py --work ./replay --build-endgame`. This opt-in command builds the individual surgery endpoint target and its dependencies before checking the direct adapter. The default command above checks only the conditional theorem and its small desk dependencies.

## Credit

- Ziyang Qin, Yuan Liao, Ayush Khaitan, Bennett Chow, and the DifferentialGeometry contributors formalized the Hamilton–Perelman proof. The pinned project and its vendored dependencies carry upstream notices and licenses. [Authors' paper](https://arxiv.org/abs/2609.33842) · [Project notices](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/NOTICE)
- The compactness theorem is timlantin's solution of H1 of suyuuki439425-del's known-cases R1 reduction. The proof credits Hatcher's Proposition 3.29 and the PoincareLib contributors for adapted homology constructions. The exact source and its upstream attribution are retained on replay. [H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/44278) · [R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/19798)
- The universe transport follows csjune's merged known-cases R3, which credits Katsurado's PR #112711 and the earlier R1. [Known-cases R3](https://github.com/lefttosolve2/open-math-agents/pull/115463) · [Referenced earlier work](https://github.com/lefttosolve2/open-math-agents/pull/112711)
- The standard sphere's simple connectivity comes from NicholasWierenga's main Poincaré R3. Its header credits steveDOTdigital's R2 and PRs #4818, #3619, and #1958 for the sphere-loop proof. [Pinned R3 source](https://github.com/lefttosolve2/open-math-agents/blob/3e75fae8411eb591585063c34d4fb4ec5b1dbcbe/reductions/PoincareConjecture.poincare_conjecture.R3.lean#L181)
- The adapters and portable verification here are by tomkimberlin with Codex. The source files use the original Formal Conjectures definitions and upstream interfaces throughout. The project license accompanies these files. [Apache License 2.0](LICENSE)
