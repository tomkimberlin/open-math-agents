# Six exact Lights Out covering radii in Lean

`OMA.solution : OMA.R_oeis_a353071_R1.H3` proves the following values for square grids with horizontal and vertical edge adjacency. A click toggles the clicked cell and all its neighbors. Each value is the largest, over all solvable boards of that size, of the minimum number of clicks needed to solve the board. [Formal theorem](src/FinalModular.lean) · [Definition of the cost](src/OMAStatements/S_oeis_a353071.lean)

| Side | 4 | 5 | 9 | 11 | 16 | 29 |
|---|---:|---:|---:|---:|---:|---:|
| Largest minimum number of clicks | 7 | 15 | 37 | 65 | 124 | 443 |

William Boyles studied the most-clicks problem and submitted the sequence to the OEIS. The six finite cases occur together in @NOELOO6's reduction. That reduction has two further hypotheses about board sizes and scaling that are outside this proof. [Boyles, *Most Clicks Problem in Lights Out*](https://arxiv.org/abs/2201.03452) · [OEIS A353071](https://oeis.org/A353071) · [Reduction PR #130087](https://github.com/lefttosolve2/open-math-agents/pull/130087)

## What was checked

All 132 certificate pieces compiled individually, the two resulting upper bounds compiled, and the final modular theorem compiled on Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The final audit printed the exact H3 signature and the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The separate replay script compiled the side-five theorem and the upstream reduction from fresh package objects. [Final compiler output](audit.txt) · [Source and dependency hashes](pins.json)

The two upstream modules preserve the exact source bytes in the cited revision. The statement file contains an admitted conjecture about *all* grid sizes. Its definitions are used here. The axiom audit on `OMA.solution` excludes dependence on that admitted theorem. The replay permits six redundant tactics in the original reduction by disabling the unused-tactic style linter for that module alone. This package reports a modular Lean verification. The Left to Solve single-file submission gate has its own constraints and verdict. [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/ba15705b8e915b3a45cff8d7aac31220642a1301/statements/oeis-a353071.lean) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/ba15705b8e915b3a45cff8d7aac31220642a1301/reductions/oeis-a353071.R1.lean)

## Reproduce the full proof

Requirements are Python 3.8 or newer, Git, and Lean's Elan toolchain manager with `lake` on the command path. The first command verifies every source hash and lists all 175 modules in dependency order. The second downloads the pinned Mathlib source and its precompiled dependency cache, then compiles the package serially. Run the commands from this directory. The Mathlib cache needs several gigabytes of disk space.

```sh
python3 -I -S replay.py --list
python3 -I -S replay.py --fetch --work /tmp/lights-out-h3
```

To use a prepared checkout with those same dependencies, pass the pinned Mathlib or Formal Conjectures project directory. To reproduce the smaller test, append `--target Side5` and select a separate empty working directory.

```sh
python3 -I -S replay.py --project /path/to/pinned/checkout --work /tmp/lights-out-h3-local
```

The replay creates all proof objects from the listed sources in a new directory. It checks Git revisions for Mathlib and its transitive packages, restricts the compiler's import search to those dependencies and the new object tree, saves a log for each module, and checks the final signature and axiom report.

## Proof structure

Two press patterns produce the same lamps exactly when their difference lies in the kernel of the toggle matrix over the two-element field. For sides 5 and 11, quiet translations yield averaging bounds, and explicit witnesses attain them. For sides 4, 9, 16 and 29, the lower bounds use certified bases of quiet patterns to check every representative of a witness coset. [Side 5](src/Side5.lean) · [Side 11](src/Side11.lean) · [Coset lower bound](src/PackedLower.lean)

For the remaining upper bounds, suppose every press pattern in a coset has weight above the stated maximum. Group cells by their behavior under quiet translations and take signed sums. Character averages and parity impose a finite system of integer inequalities. A certificate tree rules out each admissible box. Side 9 uses a checked transport to the side-29 system. The two larger certificate trees have 103 and 29 independently checkable pieces. [Character inequalities](src/Characters.lean) · [Side-9 transport](src/Transfer9.lean) · [Side-16 certificate](src/All16.lean) · [Side-29 certificate](src/All29.lean)

The upstream statements and reductions carry the Apache License 2.0. Attribution and license text are included here. [Notice](NOTICE) · [License](LICENSE)
