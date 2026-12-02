import TwoCenters

/-! # A unique unoriented quadrilateral from two individually thin attachments

The labeling and subgraph-factorization argument follows the earlier checked
order-38 certificate. The structural argument applies to any square-free base.
The two overlap sites may themselves be adjacent in the base.
-/

open SimpleGraph Finset
open scoped Classical
namespace Erdos60TwoCenters

variable {V : Type*}

private def vertices (x y : V) : Fin 4 → Bool ⊕ V :=
  ![.inl false, .inr x, .inl true, .inr y]

private noncomputable def index (x : V) : Bool ⊕ V → Fin 4
  | .inl false => 0
  | .inl true => 2
  | .inr z => if z = x then 1 else 3

private theorem forced_vertex (G : SimpleGraph V) (A : Bool → Set V) {x y : V}
    (hG : (cycleGraph 4).Free G) (ht : ∀ i, Thin G (A i))
    (sites : ∀ w, w ∈ A false → w ∈ A true → w = x ∨ w = y)
    {a b c d : Bool ⊕ V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : (attach G A).Adj a b) (hcb : (attach G A).Adj c b)
    (had : (attach G A).Adj a d) (hcd : (attach G A).Adj c d) :
    vertices x y (index x a) = a := by
  cases a with
  | inl i => cases i <;> rfl
  | inr a =>
    have one (i : Bool) (z r s : V) (hne : r ≠ s)
        (hr : r ∈ A i) (hs : s ∈ A i) (hzr : G.Adj z r) (hzs : G.Adj z s) : False :=
      hne (ht i z ⟨hr, hzr⟩ ⟨hs, hzs⟩)
    have both (i j : Bool) (hne : i ≠ j) (hi : a ∈ A i) (hj : a ∈ A j) :
        vertices x y (index x (.inr a)) = .inr a := by
      have hsite : a = x ∨ a = y := by
        cases i <;> cases j <;> first | exact (hne rfl).elim | exact sites a hi hj | exact sites a hj hi
      rcases hsite with rfl | rfl
      · simp [index, vertices]
      · by_cases e : a = x <;> simp [index, vertices, e]
    rcases b with b|b <;> rcases c with c|c <;> rcases d with d|d <;>
      simp only [attach, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true]
        at hac hbd hab hcb had hcd <;> try contradiction
    · exact both b d hbd hab had
    · exact (one b d a c hac hab hcb had.symm hcd.symm).elim
    · exact (one c a b d hbd hcb hcd hab had).elim
    · exact (one d b a c hac had hcd hab.symm hcb.symm).elim
    · exact ((free_iff_no_rectangle G).1 hG a b c d hac hbd hab hcb had hcd).elim

private def model (G : SimpleGraph V) (A : Bool → Set V) {x y : V}
    (hne : x ≠ y) (hx : x ∈ A false ∩ A true) (hy : y ∈ A false ∩ A true) :
    (cycleGraph 4).Copy (attach G A) where
  toHom := ⟨vertices x y, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact hx.1 | exact hx.2 | exact hy.1 | exact hy.2⟩
  injective' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [vertices]

private theorem sides_forced :
    ∀ p : Fin 4 → Fin 4, Function.Injective p →
      (∀ i j, (cycleGraph 4).Adj i j →
        (p i = 0 → p j ≠ 2) ∧ (p i = 2 → p j ≠ 0)) →
      ∀ i j, (cycleGraph 4).Adj (p i) (p j) ↔ (cycleGraph 4).Adj i j := by
  decide +kernel

private theorem copy_eq_model (G : SimpleGraph V) (A : Bool → Set V) {x y : V}
    (hG : (cycleGraph 4).Free G) (ht : ∀ i, Thin G (A i))
    (sites : ∀ w, w ∈ A false → w ∈ A true → w = x ∨ w = y)
    (hne : x ≠ y) (hx : x ∈ A false ∩ A true) (hy : y ∈ A false ∩ A true)
    (f : (cycleGraph 4).Copy (attach G A)) :
    f.toSubgraph = (model G A hne hx hy).toSubgraph := by
  let p (i : Fin 4) := index x (f i)
  have back (i : Fin 4) : vertices x y (p i) = f i :=
    forced_vertex G A hG ht sites (f.injective.ne (by revert i; decide : i ≠ i+2))
      (f.injective.ne (by revert i; decide : i+1 ≠ i+3))
      (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj i (i+1)))
      (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj (i+2) (i+1)))
      (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj i (i+3)))
      (f.toHom.map_adj (by revert i; decide : (cycleGraph 4).Adj (i+2) (i+3)))
  have inj : Function.Injective p := fun i j eq => f.injective <|
    (back i).symm.trans ((congrArg (vertices x y) eq).trans (back j))
  have avoid (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
      (p i = 0 → p j ≠ 2) ∧ (p i = 2 → p j ≠ 0) := by
    have edge : (attach G A).Adj (f i) (f j) := f.toHom.map_adj h
    rw [← back i, ← back j] at edge
    constructor <;> intro e e' <;> rw [e, e'] at edge <;> exact edge
  let e : cycleGraph 4 ≃g cycleGraph 4 :=
    { toEquiv := Equiv.ofBijective p ⟨inj, Finite.surjective_of_injective inj⟩
      map_rel_iff' := sides_forced p inj avoid _ _ }
  let m := model G A hne hx hy
  have factored : f = m.comp e.toCopy := by
    apply Copy.ext
    intro i
    exact (back i).symm
  rw [factored]
  change Subgraph.map (m.toHom.comp e.toHom) ⊤ = Subgraph.map m.toHom ⊤
  rw [Subgraph.map_comp, Subgraph.map_iso_top]

/-- With a square-free base, individually thin neighborhoods and exactly two
shared sites, there is exactly one four-cycle, counted as a subgraph. -/
theorem one_square {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A : Bool → Finset V)
    (hG : (cycleGraph 4).Free G) (ht : ∀ i, Thin G (A i))
    (hover : (A false ∩ A true).card = 2) :
    {S : (attach G (fun i => (A i : Set V))).Subgraph |
      Nonempty (S.coe ≃g cycleGraph 4)}.ncard = 1 := by
  classical
  obtain ⟨x, y, hne, hpair⟩ := Finset.card_eq_two.mp hover
  let B : Bool → Set V := fun i => A i
  have eqmem (z : V) : z ∈ B false ∩ B true ↔ z = x ∨ z = y := by
    change z ∈ (A false : Set V) ∩ (A true : Set V) ↔ _
    simp only [← Finset.coe_inter, hpair, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hx := (eqmem x).2 (Or.inl rfl)
  have hy := (eqmem y).2 (Or.inr rfl)
  have sites (w : V) (h₁ : w ∈ B false) (h₂ : w ∈ B true) :=
    (eqmem w).1 ⟨h₁, h₂⟩
  apply Set.ncard_eq_one.mpr
  refine ⟨(model G B hne hx hy).toSubgraph, Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨(model G B hne hx hy).isoToSubgraph.symm⟩, ?_⟩⟩
  rintro S ⟨e⟩
  have h : S ∈ Set.range (Copy.toSubgraph (A := cycleGraph 4) (B := attach G B)) := by
    rw [Copy.range_toSubgraph]
    exact ⟨e.symm⟩
  obtain ⟨f, rfl⟩ := h
  exact copy_eq_model G B hG ht sites hne hx hy f

end Erdos60TwoCenters
#print axioms Erdos60TwoCenters.one_square
