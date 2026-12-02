import Mathlib

/-! # Square-free graphs obtained by inserting two nonadjacent vertices

A fixed base graph G acquires no four-cycle when two nonadjacent centers are added
exactly when neither neighborhood contains two neighbors of any old vertex,
the new neighborhoods have at most one vertex in common, and G itself is square-free.
-/

open SimpleGraph
open scoped SimpleGraph
namespace Erdos60TwoCenters

/-- Four edges from two distinct vertices to two distinct vertices form a square. -/
theorem free_iff_no_rectangle {V : Type*} (G : SimpleGraph V) :
    (cycleGraph 4).Free G ↔
      ∀ a b c d : V, a ≠ c → b ≠ d →
        G.Adj a b → G.Adj c b → G.Adj a d → G.Adj c d → False := by
  constructor
  · intro h a b c d hac hbd hab hcb had hcd
    apply h
    have hab' := hab.ne
    have hcb' := hcb.ne
    have had' := had.ne
    have hcd' := hcd.ne
    refine ⟨⟨(![a,b,c,d] : Fin 4 → V), ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp_all [adj_comm]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro h ⟨f⟩
    exact h (f 0) (f 1) (f 2) (f 3)
      (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))

/-- The two centers are recorded by the Boolean summand. -/
def attach {V : Type*} (G : SimpleGraph V) (A : Bool → Set V) : SimpleGraph (Bool ⊕ V) where
  Adj
    | .inl _, .inl _ => False
    | .inl i, .inr v => v ∈ A i
    | .inr v, .inl i => v ∈ A i
    | .inr v, .inr w => G.Adj v w
  symm := ⟨by intro a b h; cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨by intro a; cases a <;> first | exact id | exact G.loopless.irrefl _⟩

/-- No individual center creates a square with three old vertices. -/
def Thin {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ z : V, (A ∩ G.neighborSet z).Subsingleton

theorem attach_free_iff {V : Type*} (G : SimpleGraph V) (A : Bool → Set V) :
    (cycleGraph 4).Free (attach G A) ↔
      (cycleGraph 4).Free G ∧ (∀ i, Thin G (A i)) ∧ (A false ∩ A true).Subsingleton := by
  rw [free_iff_no_rectangle, free_iff_no_rectangle]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d hac hbd
      exact h (.inr a) (.inr b) (.inr c) (.inr d) (by simpa) (by simpa)
    · intro i z b hb d hd
      by_contra hbd
      exact h (.inl i) (.inr b) (.inr z) (.inr d) (by simp) (by simpa) hb.1 hb.2 hd.1 hd.2
    · intro b hb d hd
      by_contra hbd
      exact h (.inl false) (.inr b) (.inl true) (.inr d) (by simp) (by simpa) hb.1 hb.2 hd.1 hd.2
  · rintro ⟨hold, hthin, hpair⟩ a b c d hac hbd hab hcb had hcd
    have one (i : Bool) (z x y : V) (h : x ≠ y)
        (hx : x ∈ A i) (hy : y ∈ A i) (hzx : G.Adj z x) (hzy : G.Adj z y) : False :=
      h ((hthin i z) ⟨hx,hzx⟩ ⟨hy,hzy⟩)
    have two (i j : Bool) (x y : V) (hij : i ≠ j) (hxy : x ≠ y)
        (hix : x ∈ A i) (hiy : y ∈ A i) (hjx : x ∈ A j) (hjy : y ∈ A j) : False := by
      cases i <;> cases j <;> first | exact (hij rfl).elim |
        exact hxy (hpair ⟨hix,hjx⟩ ⟨hiy,hjy⟩) | exact hxy (hpair ⟨hjx,hix⟩ ⟨hjy,hiy⟩)
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d <;>
      simp only [attach, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at * <;>
      try contradiction
    · exact two a c b d hac hbd hab had hcb hcd
    · exact one a c b d hbd hab had hcb hcd
    · exact two b d a c hbd hac hab hcb had hcd
    · exact one b d a c hac hab hcb had.symm hcd.symm
    · exact one c a b d hbd hcb hcd hab had
    · exact one d b a c hac had hcd hab.symm hcb.symm
    · exact hold a b c d hac hbd hab hcb had hcd

end Erdos60TwoCenters

#print axioms Erdos60TwoCenters.attach_free_iff
