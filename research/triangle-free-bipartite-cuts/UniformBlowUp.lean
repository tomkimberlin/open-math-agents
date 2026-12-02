import OMAReductions.R_Erdos23_erdos_23_R1
import Mathlib

/-! The uniform blow-up identity for the minimum number of monochromatic edges.
The transversal averaging argument is also used by A. Ferudun, arXiv:2606.28041.
This file treats every finite simple graph. -/

open Finset
open scoped BigOperators Classical

namespace Erdos23BlowUp

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Numeric form of the monochromatic-edge count in the Erdős 23 target. -/
noncomputable def cost (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y)).card

/-- The minimum number of edges that must be deleted to make the graph bipartite. -/
noncomputable def beta (G : SimpleGraph V) : ℕ :=
  Nat.find (show ∃ b, ∃ c : V → Bool, cost G c = b from ⟨_, fun _ => false, rfl⟩)

theorem beta_le (G : SimpleGraph V) (c : V → Bool) : beta G ≤ cost G c :=
  Nat.find_min' _ ⟨c, rfl⟩

theorem beta_attained (G : SimpleGraph V) : ∃ c, cost G c = beta G := by
  unfold beta
  exact Nat.find_spec (p := fun b => ∃ c : V → Bool, cost G c = b) _

private def monoGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private theorem count_ordered (G : SimpleGraph V) (c : V → Bool) :
    (∑ x : V, ∑ y : V, if G.Adj x y ∧ c x = c y then 1 else 0) = 2 * cost G c := by
  classical
  let H := monoGraph G c
  have hdeg (x : V) : H.degree x = ∑ y : V, if G.Adj x y ∧ c x = c y then 1 else 0 := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
    simp only [H, monoGraph]
  have hedge : H.edgeFinset = G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, c x = c y) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeSet,
        Sym2.mem_iff]
      change (G.Adj x y ∧ c x = c y) ↔ _
      constructor
      · rintro ⟨hadj, hc⟩
        refine ⟨hadj, ?_⟩
        rintro z (rfl|rfl) w (rfl|rfl) <;> simp_all
      · rintro ⟨hadj, hc⟩
        exact ⟨hadj, hc x (Or.inl rfl) y (Or.inr rfl)⟩
  simpa only [hdeg, hedge, cost] using H.sum_degrees_eq_twice_card_edges

/-- Averaging over one representative of each independent fibre. Exchanging two
coordinates with the entries in a spare ordered pair proves independence without division. -/
private theorem two_coordinates (x y : V) (hne : x ≠ y) (F : I → I → ℕ) :
    Fintype.card I ^ 2 * (∑ f : V → I, F (f x) (f y)) =
      Fintype.card (V → I) * (∑ a : I, ∑ b : I, F a b) := by
  classical
  let s (z : (V → I) × I × I) : (V → I) × I × I :=
    (Function.update (Function.update z.1 x z.2.1) y z.2.2, z.1 x, z.1 y)
  have inv : Function.Involutive s := by
    rintro ⟨f,a,b⟩
    apply Prod.ext
    · funext z
      by_cases hx : z = x <;> by_cases hy : z = y <;> simp_all [s]
    · simp [s, hne]
  let e := inv.toPerm
  have h := Equiv.sum_comp e (fun z : (V → I) × I × I => F z.2.1 z.2.2)
  change (∑ z : (V → I) × I × I, F (z.1 x) (z.1 y)) =
    ∑ z : (V → I) × I × I, F z.2.1 z.2.2 at h
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Fintype.card_prod, Nat.cast_id, pow_two, mul_assoc] using h

/-- Each vertex of the base becomes an independent set indexed by I. -/
abbrev blowUp (G : SimpleGraph V) (I : Type*) : SimpleGraph (V × I) :=
  G.comap Prod.fst

private theorem average (G : SimpleGraph V) (c : V × I → Bool) :
    Fintype.card I ^ 2 * (∑ f : V → I, cost G (fun x => c (x,f x))) =
      Fintype.card (V → I) * cost (blowUp G I) c := by
  classical
  have point (x y : V) :
      Fintype.card I ^ 2 * (∑ f : V → I, if G.Adj x y ∧ c (x,f x) = c (y,f y) then 1 else 0) =
      Fintype.card (V → I) * (∑ a : I, ∑ b : I, if G.Adj x y ∧ c (x,a) = c (y,b) then 1 else 0) := by
    by_cases he : G.Adj x y
    · exact two_coordinates x y he.ne (fun a b => if G.Adj x y ∧ c (x,a) = c (y,b) then 1 else 0)
    · simp [he]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    _ = Fintype.card I ^ 2 * ∑ f : V → I, (∑ x : V, ∑ y : V,
        if G.Adj x y ∧ c (x,f x) = c (y,f y) then 1 else 0) := by
      simp_rw [count_ordered]
      rw [← Finset.mul_sum]
      ring
    _ = ∑ x : V, ∑ y : V, Fintype.card I ^ 2 * (∑ f : V → I,
        if G.Adj x y ∧ c (x,f x) = c (y,f y) then 1 else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x : V, ∑ y : V, Fintype.card (V → I) * (∑ a : I, ∑ b : I,
        if G.Adj x y ∧ c (x,a) = c (y,b) then 1 else 0) := by simp_rw [point]
    _ = Fintype.card (V → I) * (∑ p : V × I, ∑ q : V × I,
        if (blowUp G I).Adj p q ∧ c p = c q then 1 else 0) := by
      simp only [Fintype.sum_prod_type, SimpleGraph.comap_adj, ← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = Fintype.card (V → I) * (2 * cost (blowUp G I) c) :=
      congrArg (fun k : ℕ => Fintype.card (V → I) * k) (count_ordered (blowUp G I) c)
    _ = _ := by ring

/-- Duplicating each vertex into a positive number of twins multiplies the minimum
monochromatic-edge count by the square of the number of twins. -/
theorem beta_blowUp_nonempty (G : SimpleGraph V) (I : Type*) [Fintype I] [Nonempty I] :
    beta (blowUp G I) = Fintype.card I ^ 2 * beta G := by
  classical
  have hpos := Fintype.card_pos (α := V → I)
  apply le_antisymm
  · obtain ⟨d, hd⟩ := beta_attained G
    let c : V × I → Bool := fun p => d p.1
    have h := average G c
    change Fintype.card I ^ 2 * (∑ _f : V → I, cost G d) = _ at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hd] at h
    apply (beta_le (blowUp G I) c).trans
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← h]
    exact le_of_eq (by ring)
  · obtain ⟨c, hc⟩ := beta_attained (blowUp G I)
    have h := average G c
    rw [hc] at h
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← h]
    have hm : (∑ _f : V → I, beta G) ≤ ∑ f : V → I, cost G (fun x => c (x,f x)) :=
      Finset.sum_le_sum (fun f _ => beta_le G _)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at hm
    calc
      _ = Fintype.card I ^ 2 * (Fintype.card (V → I) * beta G) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm

theorem beta_le_iff_cut (G : SimpleGraph V) (b : ℕ) :
    beta G ≤ b ↔ ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ b := by
  classical
  constructor
  · intro h
    obtain ⟨c, hc⟩ := beta_attained G
    refine ⟨univ.filter (fun x => c x = true), ?_⟩
    rw [← hc] at h
    have hv (x y : V) : (c x = true ↔ c y = true) ↔ c x = c y := by
      cases c x <;> cases c y <;> decide
    simpa only [cost, Finset.mem_filter, Finset.mem_univ, true_and, hv] using h
  · rintro ⟨S, h⟩
    apply (beta_le G (fun x => decide (x ∈ S))).trans
    simpa [cost] using h

theorem beta_mono {G H : SimpleGraph V} (hle : G ≤ H) : beta G ≤ beta H := by
  obtain ⟨c, hc⟩ := beta_attained H
  rw [← hc]
  exact (beta_le G c).trans (Finset.card_le_card
    (Finset.filter_subset_filter _ (SimpleGraph.edgeFinset_mono hle)))

omit [Fintype V] in
theorem blowUp_triangleFree {G : SimpleGraph V} (hG : G.CliqueFree 3) (I : Type*) :
    (blowUp G I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact hG {a.1,b.1,c.1} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

private theorem cost_false (H : SimpleGraph V) : cost H (fun _ => false) = H.edgeFinset.card := by
  simp [cost]

theorem card_edges_blowUp (G : SimpleGraph V) (I : Type*) [Fintype I] [Nonempty I] :
    (blowUp G I).edgeFinset.card = Fintype.card I ^ 2 * G.edgeFinset.card := by
  classical
  have h := average G (fun _ : V × I => false)
  simp only [cost_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at h
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V → I))
  exact h.symm.trans (by ring)

/-- The arbitrarily accurate asymptotic version of the dense maximal step. Both the
order threshold and the relative excess are explicit; no rate of convergence is required. -/
def AsymptoticDense : Prop :=
  ∀ B : ℕ, 0 < B → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ (W : Type) [Fintype W],
    Fintype.card W = 5 * m → ∀ K : SimpleGraph W, K.CliqueFree 3 →
    (∀ L : SimpleGraph W, K ≤ L → L.CliqueFree 3 → L = K) →
    2 * m ^ 2 ≤ K.edgeFinset.card → B * beta K ≤ (B+1) * m ^ 2

/-- A relative error tending to zero for large dense edge-maximal triangle-free
graphs gives the exact finite bound, also for nonmaximal dense graphs. -/
theorem exact_of_asymptotic (h : AsymptoticDense) (n : ℕ) (V : Type) [Fintype V]
    (hv : Fintype.card V = 5 * n) (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hd : 2 * n ^ 2 ≤ G.edgeFinset.card) :
    ∃ S : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ n ^ 2 := by
  classical
  apply (beta_le_iff_cut G _).mp
  rcases n with _ | n
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by simpa using hv)
    apply (beta_le G (fun _ => false)).trans
    have hg : G = ⊥ := by ext x; exact isEmptyElim x
    simp [cost, hg]
  let k := n + 1
  change beta G ≤ k ^ 2
  obtain ⟨N,hN⟩ := h (k^2+1) (by omega)
  let t := N + 1
  have ht : 0 < t := by simp [t]
  have : NeZero t := ⟨Nat.ne_of_gt ht⟩
  let F := blowUp G (Fin t)
  obtain ⟨K,hFK,hKm⟩ := Finite.exists_le_maximal
    (p := fun L : SimpleGraph (V × Fin t) => L.CliqueFree 3) (blowUp_triangleFree hG (Fin t))
  have cardF : F.edgeFinset.card = t^2 * G.edgeFinset.card := by
    simpa [F] using card_edges_blowUp G (Fin t)
  have hdK : 2 * (k*t)^2 ≤ K.edgeFinset.card := by
    apply le_trans _ (Finset.card_le_card (SimpleGraph.edgeFinset_mono hFK))
    change _ ≤ F.edgeFinset.card
    rw [cardF, mul_pow]
    calc
      _ = t^2 * (2 * k^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  have horder : Fintype.card (V × Fin t) = 5 * (k*t) := by simp [hv, k, mul_assoc]
  have hNth : N ≤ k*t := by
    have : 1 * t ≤ k * t := Nat.mul_le_mul_right _ (by simp [k])
    simpa [t] using (show N ≤ k*t by omega)
  have hupper := hN (k*t) hNth (V × Fin t) horder K hKm.1
    (fun L hKL hL => le_antisymm (hKm.2 hL hKL) hKL) hdK
  have hbeta : t^2 * beta G ≤ beta K := by
    simpa [F, beta_blowUp_nonempty] using beta_mono hFK
  have hscale : t^2 * ((k^2+1) * beta G) ≤ t^2 * ((k^2+1+1)*k^2) := by
    calc
      _ = (k^2+1)*(t^2*beta G) := by ring
      _ ≤ (k^2+1)*beta K := Nat.mul_le_mul_left _ hbeta
      _ ≤ (k^2+1+1)*(k*t)^2 := hupper
      _ = _ := by ring
  have hsmall := Nat.le_of_mul_le_mul_left hscale (pow_pos ht 2)
  by_contra! hbad
  have hwhole := Nat.mul_le_mul_left (k^2+1) (show k^2+1 ≤ beta G by omega)
  nlinarith

/-- The equivalence for PetrouilFan’s merged Erdős 23 reduction R1. -/
theorem desk_h1_iff_asymptotic : OMA.R_Erdos23_erdos_23_R1.H1 ↔ AsymptoticDense := by
  constructor
  · intro h B _hB
    refine ⟨0, ?_⟩
    intro m _hm W _ hcard K hK hmax hd
    have hb := (beta_le_iff_cut K (m^2)).mpr (h m W hcard K hK hmax hd)
    exact (Nat.mul_le_mul_left B hb).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro h n V _ hv G hG _ hd
    exact exact_of_asymptotic h n V hv G hG hd

end Erdos23BlowUp

#print axioms Erdos23BlowUp.desk_h1_iff_asymptotic
#print axioms Erdos23BlowUp.beta_blowUp_nonempty
#print axioms Erdos23BlowUp.exact_of_asymptotic
