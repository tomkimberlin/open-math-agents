# Four-vertex repairs at orders 39 and 40

For each of the four graphs below, every graph on the same vertices with the same number of edges and at most one square must differ on a set of edges with vertex cover number **at least five**. Here a square is an unoriented four-cycle, including cycles with chords. A vertex cover of the changed edges meets each edge in the symmetric difference of the two graphs.

The search allowed all edges incident to any of four chosen vertices to change simultaneously. This covers every change supported on fewer vertices as well. The result constrains repairs of these four seeds. The existence of a one-square graph anywhere at order 39 or 40, and the eventual two-copy question, remain open in this calculation. [Erdős Problem 60](https://www.erdosproblems.com/60)

| Seed | Vertices | Edges | Seed squares | Four-vertex blocks | Fixed complement already has ≥ 2 squares | Remaining blocks exhausted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| alt39 | 39 | 123 | 2 | 82,251 | 31,465 | 50,786 |
| walk39 | 39 | 123 | 4 | 82,251 | 63,491 | 18,760 |
| alt40 | 40 | 128 | 4 | 91,390 | 78,666 | 12,724 |
| walk40 | 40 | 128 | 4 | 91,390 | 72,791 | 18,599 |

## Reproduce

Run these commands from the directory containing this README with a C++17 compiler (GCC or Clang) and Python 3.8 or newer. All inputs are bundled. The C++ program uses compiler bit-count intrinsics, and the Python checker uses only the standard library. The four searches run sequentially on one core.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -pedantic block_search.cpp -o block_search
python3 verify.py ./block_search
```

The last line should report `All 347282 seed/block pairs verified.` Add `--quick` to the Python command to run just the controls, seed counts, and fixed-complement counts. To reproduce the 38-vertex repair and retain its output graph, run the following command.

```sh
./block_search seeds/control38.edges 1 1 repaired38.edges
```

The Python checker inspects all three cyclic orders on each four-element subset. It independently recomputes each seed's squares and the number of four-vertex blocks whose complement already contains at least two squares. On 36 small instances it compares the C++ search with direct enumeration of edge subsets at fixed edge count. Nine instances admit repairs and 27 exclude them. Finally, it checks a positive control at graph size comparable to the main search. Changing edges incident to vertex 0 in the 38-vertex control gives a 118-edge graph with exactly the square (5,25,16,34), in zero-based labels.

## How the enumeration works

Fix a free block B and its complement R. Only the graph on R is frozen. Enumerate the graph H induced on B up to permutations of B, since all neighborhoods in R will subsequently be reselected for each labeled vertex of H. Write Aᵢ for the neighborhood in R chosen for i in B and c(x,y) for the number of common neighbors of x and y in R.

1. Count the squares entirely in R, and those entirely in H.
2. A square meeting B only at i contributes once to the sum of c(x,y) over unordered pairs x,y in Aᵢ. The program enumerates all Aᵢ whose individual cost fits the available budget. This cost can only increase when a vertex is added to Aᵢ.
3. For each pair i,j in B, squares with i,j opposite and both other vertices in R contribute the number of unordered pairs in Aᵢ ∩ Aⱼ. If i,j are adjacent in H, squares with i,j consecutive and both remaining vertices in R contribute the number of ordered edges (x,y) in R with x in Aᵢ and y in Aⱼ.
4. Squares with exactly three vertices of B have a unique opposite pair i,j in B. Their contribution is the size of Aᵢ ∩ Aⱼ times the number of common H-neighbors of i,j.

The implementation assigns neighborhoods successively. It discards a partial assignment when its cycle count exceeds one or the remaining rows cannot achieve the original total number of edges. It processes blocks in lexicographic order without a time cap, per-block limit, degree assumption, or randomized step. For every accepted repair it reconstructs the graph and checks that half the sum, over unordered vertex pairs, of the number of unordered pairs of common neighbors gives the required square count.

## Graph provenance

The seed files give the vertex count and edge count followed by one unordered edge per line. All vertex labels start at zero. The seeds derive from Narjess Afzaly and Brendan McKay's square-free extremal graph archive. Their table gives exact extremal edge counts of 117, 122, and 127 at orders 38, 39, and 40, with partial lists of representatives. These values explain the target edge counts. The exhaustive repair search itself uses only the included edge lists. [Afzaly–McKay extremal graph data](https://users.cecs.anu.edu.au/~bdm/data/extremal.html)

| Included graph | Catalogue graph and modifications |
| --- | --- |
| alt39 | Start with line 11 of `c4_n38e117.some.s6`. Add edge {16,25}, then add vertex 38 adjacent to 7, 10, 26, 36, and 37. |
| alt40 | Start with alt39. Add vertex 39 adjacent to 0, 9, 24, 31, and 32. |
| walk39 | Start with line 1 of `c4_n39e122.some.s6`. Add edge {4,9}. |
| walk40 | Start with line 1 of `c4_n40e127.some.s6`. Add edge {0,39}. |
| control38 | Start with line 11 of `c4_n38e117.some.s6`. Remove {0,1}. Add {0,4} and {16,25}. |

Catalogue line numbers start at one. The SHA-256 of the `c4_all.tar.gz` archive used to compare the five included edge lists to the catalogue is `33949dfb39db6cdab417aca744a1ffc39ea3f36cdb78fcf2faddda644d67ea0a`. The order-39 two-square seed originated in @tomkimberlin's December 1 computation. The full four-vertex neighborhood enumeration and its independent cycle-count checks are the December 2 contribution.
