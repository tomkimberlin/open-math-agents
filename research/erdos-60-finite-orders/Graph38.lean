import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Erdős 60 at 38 vertices

This graph has 118 edges and exactly one four-cycle in the subgraph sense,
with cyclic order 5, 25, 16, 34. McKay’s census gives ex(38, C₄) = 117.
Together these facts give a finite obstruction at order 38.

The adjacency lists come from graph 11 of c4_n38e117.some.s6, with edge
(16,25) added. File numbering starts at one and vertex numbering at zero.
The file checks the edge count and unique four-cycle. The extremal number
is supplied by the census.

Contributor: @tomkimberlin, assisted by Codex.
https://users.cecs.anu.edu.au/~bdm/data/extremal.html
-/

namespace Erdos60Graph38

open SimpleGraph

abbrev V := Fin 38

/-- Adjacency lists in increasing vertex order. -/
def neighbors : V → Finset V :=
  ![
    {1, 2, 3, 10, 18, 32},
    {0, 2, 6, 8, 23, 25},
    {0, 1, 7, 14, 17, 30, 33},
    {0, 4, 5, 10, 24, 26},
    {3, 5, 6, 13, 21, 30},
    {3, 4, 7, 9, 16, 25, 34},
    {1, 4, 8, 11, 27, 31, 36},
    {2, 5, 9, 14, 22, 27},
    {1, 6, 9, 15, 19, 26, 35},
    {5, 7, 8, 12, 19, 29},
    {0, 3, 11, 12, 20, 35},
    {6, 10, 12, 16, 17, 27},
    {9, 10, 11, 13, 23, 29, 33},
    {4, 12, 14, 15, 23, 32, 37},
    {2, 7, 13, 15, 20, 31},
    {8, 13, 14, 16, 18, 26},
    {5, 11, 15, 17, 18, 25, 34},
    {2, 11, 16, 19, 24, 30, 37},
    {0, 15, 16, 21, 22, 29, 36},
    {8, 9, 17, 20, 21, 37},
    {10, 14, 19, 21, 25, 28, 31},
    {4, 18, 19, 20, 22, 33},
    {7, 18, 21, 23, 24, 27, 35},
    {1, 12, 13, 22, 24, 25},
    {3, 17, 22, 23, 26, 31},
    {1, 5, 16, 20, 23, 28},
    {3, 8, 15, 24, 28, 33},
    {6, 7, 11, 22, 28, 32},
    {20, 25, 26, 27, 29, 30, 32},
    {9, 12, 18, 28, 30, 36},
    {2, 4, 17, 28, 29, 35},
    {6, 14, 20, 24, 34, 36},
    {0, 13, 27, 28, 34, 37},
    {2, 12, 21, 26, 34},
    {5, 16, 31, 32, 33, 35},
    {8, 10, 22, 30, 34},
    {6, 18, 29, 31, 37},
    {13, 17, 19, 32, 36}
  ]

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem symmetric_rows :
    ∀ a b : V, b ∈ neighbors a → a ∈ neighbors b := by decide +kernel

def graph : SimpleGraph V where
  Adj a b := b ∈ neighbors a
  symm := ⟨symmetric_rows⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel graph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (b ∈ neighbors a))

theorem edge_count : graph.edgeFinset.card = 118 := by
  have count : (Finset.univ.filter fun p : V × V => p.2 ∈ neighbors p.1).card = 236 := by
    decide +kernel
  have h := graph.two_mul_card_edgeFinset
  change 2 * graph.edgeFinset.card =
    (Finset.univ.filter fun p : V × V => p.2 ∈ neighbors p.1).card at h
  omega

/-- Going around the one unoriented square. -/
def vertex : Fin 4 → V := ![5,25,16,34]

def index (v : V) : Fin 4 :=
  if v = 5 then 0 else if v = 25 then 1 else if v = 16 then 2 else 3

/-- Outside these four vertices, any other vertex has at most one common neighbor. -/
private theorem codegrees : ∀ a c : V, a ≠ c → vertex (index a) ≠ a →
    ((neighbors a) ∩ (neighbors c)).card ≤ 1 := by decide +kernel

/-- A vertex on any simple four-cycle belongs to the displayed four vertices. -/
private theorem square_vertex {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : graph.Adj a b) (hcb : graph.Adj c b)
    (had : graph.Adj a d) (hcd : graph.Adj c d) : vertex (index a) = a := by
  by_contra hn
  exact hbd ((Finset.card_le_one_iff.mp (codegrees a c hac hn))
    (Finset.mem_inter.mpr ⟨hab,hcb⟩) (Finset.mem_inter.mpr ⟨had,hcd⟩))

private theorem all_square_vertices (f : (cycleGraph 4).Copy graph) (i : Fin 4) :
    vertex (index (f i)) = f i := by
  exact square_vertex (f.injective.ne (by revert i; decide : i ≠ i+2))
    (f.injective.ne (by revert i; decide : i+1 ≠ i+3))
    (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj i (i+1)))
    (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj (i+2) (i+1)))
    (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj i (i+3)))
    (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj (i+2) (i+3)))

private def standard : (cycleGraph 4).Copy graph where
  toHom := ⟨vertex, by decide +kernel⟩
  injective' := by change Function.Injective vertex; decide +kernel

private theorem local_square : ∀ p : Fin 4 → Fin 4, Function.Injective p →
    (∀ i j, (cycleGraph 4).Adj i j → graph.Adj (vertex (p i)) (vertex (p j))) →
    ∀ i j, (cycleGraph 4).Adj (p i) (p j) ↔ (cycleGraph 4).Adj i j := by
  decide +kernel

private theorem only_square (f : (cycleGraph 4).Copy graph) :
    f.toSubgraph = standard.toSubgraph := by
  let p (i : Fin 4) := index (f i)
  have back (i) : vertex (p i) = f i := all_square_vertices f i
  have inj : Function.Injective p := by
    intro i j eq
    exact f.injective ((back i).symm.trans ((congrArg vertex eq).trans (back j)))
  have preserve : ∀ i j, (cycleGraph 4).Adj i j →
      graph.Adj (vertex (p i)) (vertex (p j)) := by
    intro i j adjacent
    simpa only [back, Copy.toHom_apply] using f.toHom.map_adj adjacent
  let e : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
      map_rel_iff' := local_square p inj preserve _ _ }
  have factored : f = standard.comp e.toCopy := by
    apply Copy.ext
    intro i
    change f i = vertex (p i)
    exact (back i).symm
  rw [factored]
  change Subgraph.map (standard.toHom.comp e.toHom) ⊤ = Subgraph.map standard.toHom ⊤
  rw [Subgraph.map_comp, Subgraph.map_iso_top]

/-- Exactly one subgraph of the 118-edge graph is isomorphic to the four-cycle.
The count is the unoriented, not necessarily induced copy count in Erdős 60. -/
theorem four_cycle_count :
    {H : graph.Subgraph | Nonempty (H.coe ≃g cycleGraph 4)}.ncard = 1 := by
  classical
  apply Set.ncard_eq_one.mpr
  refine ⟨standard.toSubgraph, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨standard.isoToSubgraph.symm⟩, ?_⟩⟩
  rintro H ⟨e⟩
  have h : H ∈ Set.range (Copy.toSubgraph (A := cycleGraph 4) (B := graph)) := by
    rw [Copy.range_toSubgraph]
    exact ⟨e.symm⟩
  obtain ⟨f,rfl⟩ := h
  exact only_square f

end Erdos60Graph38

#print axioms Erdos60Graph38.edge_count
#print axioms Erdos60Graph38.four_cycle_count
