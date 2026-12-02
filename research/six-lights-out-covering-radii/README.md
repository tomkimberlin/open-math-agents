# Six exact Lights Out covering radii

On a square grid a click toggles its own light and its horizontal and vertical neighbors on the board. The quantity below is the largest, over all solvable light patterns, of the minimum number of clicks that solve that pattern. Each row of the table has an explicit light pattern attaining the bound.

| Side | Quiet-space dimension | Cells fixed by every quiet translation | Maximum minimum clicks |
| ---: | ---: | ---: | ---: |
| 4 | 4 | 0 | 7 |
| 5 | 2 | 5 | 15 |
| 9 | 8 | 1 | 37 |
| 11 | 6 | 9 | 65 |
| 16 | 8 | 0 | 124 |
| 29 | 10 | 53 | 443 |

William Boyles studied this version of the most-clicks problem and recorded the values for sides 4, 5, 9, 11 and 16 in OEIS A353071. The six particular values form hypothesis H3 of @NOELOO6's Left to Solve reduction. This companion addresses those finite cases. [Boyles's paper](https://arxiv.org/abs/2201.03452) · [OEIS A353071](https://oeis.org/A353071) · [Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/130087)

## Reproduce the checks

Place the five files in the same directory. Run this command with Python 3.8 or later. It uses the standard library and performs all arithmetic with integers.

```sh
python3 -I -S verify.py
```

`results.txt` records the expected output. `boards.json` gives each lamp pattern and one solving press pattern. Row zero is the top row. Within each hexadecimal row, bit zero is the leftmost cell. `upper-certificates.json.gz` contains three ordinary JSON trees of parity splits and nonnegative integer multipliers.

## How the lower bounds are checked

The script builds the toggle matrix over the two-element field directly from Manhattan adjacency. A quiet press pattern lies in its kernel. For a specified first press row, making the lights in the preceding row go out determines every subsequent press row. The checker uses this recurrence to generate quiet patterns. It then independently verifies that every generator maps to zero, that the generators are independent, and that their number equals the nullity obtained by eliminating the full toggle matrix.

Two press patterns give the same lamp pattern exactly when their difference is quiet. For each example the script checks the stated lamps and enumerates the entire coset of presses giving those lamps. The largest enumeration contains 1,024 press patterns, for the 29×29 witness.

## How the upper bounds are checked

Label each cell by the column of its coordinates in the quiet generators. The zero label marks a cell that never flips. For any other cell, exactly half of all quiet translates flip it. If the board has N cells and f fixed cells, the average press weight over its quiet translates is at most (N+f)/2. This gives 15 and 65 on sides 5 and 11.

For the remaining sides let K be the displayed target, and suppose a coset has minimum at least K+1. Assign each press a spin of +1 where it is used and −1 elsewhere. A translation multiplies each spin by the sign of its binary character. Group the cells with the same nonzero label. Pick an independent basis for the span of the labels with odd group sizes. Average first over translations with a fixed restriction to this span. Groups outside the span cancel, and all fixed sites together contribute at most f. The checker computes these fibers and directly verifies every character average.

For each retained label j, let xⱼ be the sum of its spins and mⱼ be its group size. Write Sₛⱼ for its sign at character parameter s and h = N+f−2(K+1). The hypothetical coset gives the following simultaneous conditions.

- Each row has ∑ⱼ Sₛⱼ xⱼ ≥ −h.
- Each xⱼ has the parity of mⱼ and absolute value at most mⱼ.
- Each xⱼ also has absolute value at most h. Multiply the row inequalities by 1+Sₛⱼ or 1−Sₛⱼ and sum over s. Orthogonality isolates xⱼ. The checker verifies balance and orthogonality for the actual finite tables.
- The coordinates corresponding to the chosen independent basis can simultaneously be made positive by a quiet translation. Their group sizes are odd, so their values have magnitude at least one. Translation permutes the rows of the inequalities.

The resulting parity intervals are already inconsistent for side 4. At sides 9, 16 and 29 the checker reads one tree per board. An internal node splits one coordinate at a value of its prescribed parity. Its two children cover all permitted integer points in the parent box. At a leaf, nonnegative integer multipliers wₛ combine the row inequalities. Setting cⱼ = ∑ₛ wₛ Sₛⱼ yields the required lower bound ∑ⱼ cⱼ xⱼ ≥ −h∑ₛ wₛ. The checker maximizes the left side over the box by choosing the high endpoint for each nonnegative coefficient and the low endpoint for each negative coefficient. Every leaf's maximum is strictly below the required lower bound.

The integer multipliers were found by a search using linear programming. Rechecking them requires only the enclosed integers. The 9×9 certificate in this package is direct. The companion Lean development uses a transfer from its 29×29 Walsh system for that case. This Python replay independently verifies the finite calculations. The Lean development additionally formalizes their implication for the project's `worstCost` definition.
