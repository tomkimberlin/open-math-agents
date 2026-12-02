import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-! Vertex reattachment at the unique square. The maximum neighborhood criterion
was stated in Left to Solve note #997949 by tunwinlat. Our residual restriction
compares arbitrary pairs of vertices that can be attached to the common core. -/
open SimpleGraph Finset
open scoped Classical
namespace OMA.Erdos60Attachment

variable {V : Type*}

/-- The graph of pairs which cannot both be neighbors of a new vertex. -/
def conflicts (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ a, H.Adj x a ∧ H.Adj y a
  symm := ⟨fun _ _ h => ⟨h.1.symm, by obtain ⟨w, h₁, h₂⟩ := h.2; exact ⟨w, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Attach one new vertex to exactly the specified set of old vertices. -/
def attach (H : SimpleGraph V) (s : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | some x, none | none, some x => x ∈ s
    | some x, some y => H.Adj x y
  symm := by constructor; rintro (_|x) (_|y) h <;> first | exact h | exact h.symm
  loopless := by constructor; rintro (_|x); exacts [id, H.irrefl]

/-- The diagonal distinction allows using this with graphs containing triangles. -/
theorem free_iff_common (G : SimpleGraph V) :
    (cycleGraph 4).Free G ↔
      ∀ {x y a b : V}, x ≠ y → G.Adj x a → G.Adj y a →
        G.Adj x b → G.Adj y b → a = b := by
  constructor
  · intro h x y a b hxy hxa hya hxb hyb
    by_contra hab
    let f : Fin 4 → V := ![x, a, y, b]
    have inj : Function.Injective f := by
      intro i j heq
      fin_cases i <;> fin_cases j <;> simp [f] at heq ⊢ <;>
        first | contradiction | exact hxa.ne heq | exact hxa.ne heq.symm
              | exact hya.ne heq | exact hya.ne heq.symm
              | exact hxb.ne heq | exact hxb.ne heq.symm
              | exact hyb.ne heq | exact hyb.ne heq.symm
              | exact hxy heq.symm | exact hab heq.symm
    apply h
    exact ⟨⟨⟨f, by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | first | exact hxa | exact hxa.symm | exact hya | exact hya.symm
                | exact hxb | exact hxb.symm | exact hyb | exact hyb.symm⟩, inj⟩⟩
  · rintro h ⟨f⟩
    have mapEdge (i j : Fin 4) (e : (cycleGraph 4).Adj i j) := f.toHom.map_rel e
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have bad : f 1 = f 3 := h h02 (mapEdge 0 1 (by decide)) (mapEdge 2 1 (by decide))
      (mapEdge 0 3 (by decide)) (mapEdge 2 3 (by decide))
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective bad)


theorem free_attach_iff (H : SimpleGraph V) (s : Finset V) :
    (cycleGraph 4).Free (attach H s) ↔
      (cycleGraph 4).Free H ∧ (conflicts H).IsIndepSet s := by
  rw [free_iff_common, free_iff_common]
  constructor
  · intro h
    constructor
    · intro x y a b hxy hxa hya hxb hyb
      apply Option.some.inj
      exact h (x := some x) (y := some y) (a := some a) (b := some b)
        (by simpa using hxy) hxa hya hxb hyb
    · rintro x hx y hy hxy ⟨_, w, hxw, hyw⟩
      have he := h (x := some x) (y := some y) (a := none) (b := some w)
        (by simpa using hxy) hx hy hxw hyw
      cases he
  · rintro ⟨h, hi⟩
    have block {x y z : V} (hx : x ∈ s) (hy : y ∈ s)
        (h₁ : H.Adj x z) (h₂ : H.Adj y z) : x = y := by
      by_contra hne
      exact hi hx hy hne ⟨hne, z, h₁, h₂⟩
    rintro (_|x) (_|y) (_|a) (_|b) hxy hxa hya hxb hyb <;>
      simp_all [attach] <;>
      first | exact h hxy hxa hya hxb hyb
            | exact block hxa hxb hya.symm hyb.symm
            | exact block hya hyb hxa.symm hxb.symm
            | exact hxy (block hxa hya hxb hyb)
            | exact hxy (block hxb hyb hxa hya)

theorem card_edges_attach [Fintype V] (H : SimpleGraph V) (s : Finset V) :
    (attach H s).edgeFinset.card = (attach H ∅).edgeFinset.card + s.card := by
  classical
  have hdel : (attach H s).deleteIncidenceSet none = attach H ∅ := by
    ext x y
    cases x <;> cases y <;> simp [deleteIncidenceSet_adj, attach]
  have hset : (attach H s).neighborFinset none = s.image some := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [attach]
  have hd : (attach H s).degree none = s.card := by
    rw [← card_neighborFinset_eq_degree, hset, card_image_of_injective _ (Option.some_injective V)]
  have he := (attach H s).card_edgeFinset_deleteIncidenceSet none
  have hcount := congrArg (fun G : SimpleGraph (Option V) => G.edgeSet.ncard) hdel
  have eqCount (G : SimpleGraph (Option V)) [Fintype G.edgeSet] :
      G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  change ((attach H s).deleteIncidenceSet none).edgeSet.ncard =
    (attach H ∅).edgeSet.ncard at hcount
  rw [eqCount, eqCount] at hcount
  rw [hcount, hd] at he
  have hle := (attach H s).degree_le_card_edgeFinset none
  rw [hd] at hle
  omega

/-- Every maximum-edge square-free attachment realizes a maximum independent
set of its conflict graph. This is the neighborhood replacement of #997949. -/
theorem maximum_of_extremal [Fintype V] (H : SimpleGraph V) (s : Finset V)
    (hf : (cycleGraph 4).Free (attach H s))
    (he : (attach H s).edgeFinset.card =
      extremalNumber (Fintype.card (Option V)) (cycleGraph 4)) :
    (conflicts H).IsMaximumIndepSet s := by
  classical
  obtain ⟨hH, hs⟩ := (free_attach_iff H s).1 hf
  refine ⟨hs, ?_⟩
  intro t ht
  have le := card_edgeFinset_le_extremalNumber ((free_attach_iff H t).2 ⟨hH, ht⟩)
  rw [← he, card_edges_attach H t, card_edges_attach H s] at le
  omega

private theorem indep_insert (F : SimpleGraph V) {s : Finset V} {x : V}
    (hi : F.IsIndepSet s) (hx : ∀ y ∈ s, ¬ F.Adj x y) :
    F.IsIndepSet (insert x s : Finset V) := by
  rw [coe_insert]
  apply Set.Pairwise.insert hi
  exact fun y hy _ => ⟨hx y hy, fun h => hx y hy h.symm⟩

/-- All pairs in the residual set have unique common neighbors in the graph
with the attachment vertex removed. In a one-square counterexample, the core
consists of the neighbors off the two incident square sides. -/
theorem unique_common_of_residual [Fintype V] (H : SimpleGraph V) (core : Finset V) (a : V)
    (hf : (cycleGraph 4).Free (attach H (insert a core)))
    (he : (attach H (insert a core)).edgeFinset.card =
      extremalNumber (Fintype.card (Option V)) (cycleGraph 4))
    {x y : V} (hxy : x ≠ y) (hx : x ∉ core) (hy : y ∉ core)
    (hxc : ∀ z ∈ core, ¬ (conflicts H).Adj x z)
    (hyc : ∀ z ∈ core, ¬ (conflicts H).Adj y z) :
    ∃! w, H.Adj x w ∧ H.Adj y w := by
  classical
  obtain ⟨hH, hi⟩ := (free_attach_iff H _).1 hf
  have hiCore : (conflicts H).IsIndepSet core := hi.mono (by simp)
  have hm := maximum_of_extremal H _ hf he
  have hc : (conflicts H).Adj x y := by
    by_contra hneg
    have hiy := indep_insert _ hiCore hyc
    have hix : (conflicts H).IsIndepSet (insert x (insert y core) : Finset V) := by
      apply indep_insert _ hiy
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hneg
      · exact hxc z hz
    have le := hm.maximum _ hix
    rw [card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hy] at le
    have hu := card_insert_le a core
    omega
  obtain ⟨w, hw₁, hw₂⟩ := hc.2
  exact ⟨w, ⟨hw₁, hw₂⟩, fun z hz => (free_iff_common H).1 hH hxy hz.1 hz.2 hw₁ hw₂⟩


/-- Vertices individually compatible with all core neighbors. -/
noncomputable def residual [Fintype V] (H : SimpleGraph V) (core : Finset V) : Finset V :=
  univ.filter fun x => x ∉ core ∧ ∀ z ∈ core, ¬ (conflicts H).Adj x z

/-- Distinct residual points have a unique witness, so two anchors give
injective coordinates for all residual vertices off their common neighborhood. -/
theorem residual_off_line [Fintype V] (H : SimpleGraph V) (core : Finset V) (u : V)
    (hf : (cycleGraph 4).Free (attach H (insert u core)))
    (he : (attach H (insert u core)).edgeFinset.card =
      extremalNumber (Fintype.card (Option V)) (cycleGraph 4))
    {a b c : V} (ha : a ∈ residual H core) (hb : b ∈ residual H core)
    (hab : a ≠ b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    ((residual H core).filter fun x => ¬ H.Adj x c).card ≤
      (H.degree a - 1) * (H.degree b - 1) := by
  classical
  let off := (residual H core).filter fun x => ¬ H.Adj x c
  have common {x y : V} (hx : x ∈ residual H core) (hy : y ∈ residual H core)
      (hne : x ≠ y) : ∃! w, H.Adj x w ∧ H.Adj y w := by
    obtain ⟨h₁, h₂⟩ := (mem_filter.mp hx).2
    obtain ⟨h₃, h₄⟩ := (mem_filter.mp hy).2
    exact unique_common_of_residual H core u hf he hne h₁ h₃ h₂ h₄
  have witness (p : V) (hp : p ∈ residual H core) (hpc : H.Adj p c) (x : ↥off) :
      ∃ w : ↥((H.neighborFinset p).erase c), H.Adj x.val w.val := by
    obtain ⟨hx, hxc⟩ := mem_filter.mp x.property
    have hpx : p ≠ x.val := fun e => hxc (e ▸ hpc)
    obtain ⟨w, ⟨hpw, hxw⟩, _⟩ := common hp hx hpx
    have hwc : w ≠ c := fun e => hxc (e ▸ hxw)
    exact ⟨⟨w, mem_erase.mpr ⟨hwc, (H.mem_neighborFinset _ _).2 hpw⟩⟩, hxw⟩
  choose f hfx using witness a ha hac
  choose g hgx using witness b hb hbc
  have cc {x y r t : V} (hne : x ≠ y) (h₁ : H.Adj x r) (h₂ : H.Adj y r)
      (h₃ : H.Adj x t) (h₄ : H.Adj y t) : r = t :=
    (free_iff_common H).1 ((free_attach_iff H _).1 hf).1 hne h₁ h₂ h₃ h₄
  have hfg (x : ↥off) : (f x).val ≠ (g x).val := by
    intro eq
    obtain ⟨wc, wf⟩ := mem_erase.mp (f x).property
    obtain ⟨_, wg⟩ := mem_erase.mp (g x).property
    exact wc (cc hab ((H.mem_neighborFinset _ _).1 wf)
      (eq ▸ (H.mem_neighborFinset _ _).1 wg) hac hbc)
  have hinj : Function.Injective (fun x : ↥off => (f x, g x)) := by
    intro x y eq
    apply Subtype.ext
    by_contra hne
    have ef := congrArg (fun z : ↥((H.neighborFinset a).erase c) ×
      ↥((H.neighborFinset b).erase c) => z.1.val) eq
    have eg := congrArg (fun z : ↥((H.neighborFinset a).erase c) ×
      ↥((H.neighborFinset b).erase c) => z.2.val) eq
    change (f x).val = (f y).val at ef
    change (g x).val = (g y).val at eg
    exact hfg x (cc hne (hfx x) (ef ▸ hfx y) (hgx x) (eg ▸ hgx y))
  have bound := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_coe, Fintype.card_prod,
    card_erase_of_mem ((H.mem_neighborFinset _ _).2 hac),
    card_erase_of_mem ((H.mem_neighborFinset _ _).2 hbc), card_neighborFinset_eq_degree]
    using bound

end OMA.Erdos60Attachment

open SimpleGraph Finset
open scoped Classical
namespace OMA.Erdos60Attachment

variable {V : Type*} [Fintype V]

/-- Remove the distinguished vertex with its incident edges. -/
abbrev withoutVertex (F : SimpleGraph V) (v : V) : SimpleGraph {w : V // w ≠ v} :=
  F.comap Subtype.val

/-- The old neighbors of the distinguished vertex, regarded as surviving vertices. -/
noncomputable def oldNeighbors (F : SimpleGraph V) (v : V) : Finset {w : V // w ≠ v} :=
  univ.filter fun w => F.Adj v w.val

noncomputable def attachIso (F : SimpleGraph V) (v : V) :
    attach (withoutVertex F v) (oldNeighbors F v) ≃g F where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    rintro (_|x) (_|y) <;> simp [attach, oldNeighbors, withoutVertex, SimpleGraph.adj_comm]

/-- Apply the quantitative reattachment obstruction on the original finite
vertex set of any extremal square-free graph, removing one neighbor from the core. -/
theorem residual_bound_at_vertex (F : SimpleGraph V) (v : V)
    (hfree : (cycleGraph 4).Free F)
    (hedges : F.edgeFinset.card = extremalNumber (Fintype.card V) (cycleGraph 4))
    (u : {w : V // w ≠ v}) (hvu : F.Adj v u.val)
    {a b c : {w : V // w ≠ v}}
    (ha : a ∈ residual (withoutVertex F v) ((oldNeighbors F v).erase u))
    (hb : b ∈ residual (withoutVertex F v) ((oldNeighbors F v).erase u))
    (hab : a ≠ b) (hac : F.Adj a.val c.val) (hbc : F.Adj b.val c.val) :
    ((residual (withoutVertex F v) ((oldNeighbors F v).erase u)).filter
      fun w => ¬ F.Adj w.val c.val).card ≤
      ((withoutVertex F v).degree a - 1) * ((withoutVertex F v).degree b - 1) := by
  classical
  have hu : u ∈ oldNeighbors F v := by simpa [oldNeighbors] using hvu
  apply residual_off_line (withoutVertex F v) ((oldNeighbors F v).erase u) u
    (a := a) (b := b) (c := c) _ _ ha hb hab hac hbc
  · convert (free_congr_right (attachIso F v)).mpr hfree using 2
    ext z
    simp only [mem_insert, mem_erase]
    by_cases hzu : z = u <;> simp_all
  · have base : (attach (withoutVertex F v) (oldNeighbors F v)).edgeFinset.card =
        extremalNumber (Fintype.card (Option {w : V // w ≠ v})) (cycleGraph 4) := by
      rw [(attachIso F v).card_edgeFinset_eq, Fintype.card_congr (Equiv.optionSubtypeNe v)]
      exact hedges
    convert base using 1
    apply congrArg (fun s : Finset {w : V // w ≠ v} =>
      (attach (withoutVertex F v) s).edgeFinset.card)
    ext z
    simp only [mem_insert, mem_erase]
    by_cases hzu : z = u <;> simp_all

end OMA.Erdos60Attachment

#print axioms OMA.Erdos60Attachment.free_iff_common
#print axioms OMA.Erdos60Attachment.free_attach_iff
#print axioms OMA.Erdos60Attachment.maximum_of_extremal
#print axioms OMA.Erdos60Attachment.unique_common_of_residual
#print axioms OMA.Erdos60Attachment.residual_off_line
#print axioms OMA.Erdos60Attachment.residual_bound_at_vertex
