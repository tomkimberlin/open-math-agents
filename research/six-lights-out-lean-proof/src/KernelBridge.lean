import OMAStatements.S_oeis_a353071

namespace LightsOutBridge

open OMA.S_oeis_a353071
open scoped BigOperators Matrix

abbrev Board (n : ℕ) := Cell n → ZMod 2

def Quiet {n : ℕ} (q : Board n) : Prop := (toggleMatrix n).mulVec q = 0

theorem quiet_iff_same {n : ℕ} {a b : Board n} :
    Quiet (b - a) ↔ (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a := by
  rw [Quiet, Matrix.mulVec_sub, sub_eq_zero]

theorem worstCost_le_of_quiet {n k : ℕ}
    (h : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k) :
    worstCost n ≤ k := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  obtain ⟨q, hq, hk⟩ := h a
  apply le_trans (csInf_le (OrderBot.bddBelow _) ?_) hk
  refine ⟨a + q, ?_, rfl⟩
  simpa [Matrix.mulVec_add, Quiet] using congrArg ((toggleMatrix n).mulVec a + ·) hq

theorem le_worstCost_of_quiet {n k : ℕ}
    (h : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    k ≤ worstCost n := by
  obtain ⟨a,ha⟩ := h
  unfold worstCost
  apply le_csSup_of_le (Set.finite_range _).bddAbove (Set.mem_range_self a)
  change k ≤ sInf { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }
  apply le_csInf (s := { d : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = d }) ⟨weight a,a,rfl,rfl⟩
  rintro _ ⟨b,hb,rfl⟩
  simpa only [add_sub_cancel] using ha (b - a) (quiet_iff_same.mpr hb)

theorem worstCost_eq_of_quiet {n k : ℕ}
    (hu : ∀ a : Board n, ∃ q : Board n, Quiet q ∧ weight (a + q) ≤ k)
    (hl : ∃ a : Board n, ∀ q : Board n, Quiet q → k ≤ weight (a + q)) :
    worstCost n = k := le_antisymm (worstCost_le_of_quiet hu) (le_worstCost_of_quiet hl)

theorem binary_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

def bitWeight (z : ZMod 2) : ℕ := if z = 0 then 0 else 1

theorem weight_eq_sum {n : ℕ} (a : Board n) : weight a = ∑ c, bitWeight (a c) := by
  classical
  simp only [weight, Finset.card_filter, bitWeight, ite_not]

def columnBound {n m : ℕ} (q : Fin m → Board n) (c : Cell n) : ℕ :=
  max (∑ t, bitWeight (q t c)) (∑ t, bitWeight (1 + q t c))

/-- A finite family of quiet translates gives a covering-radius upper bound by averaging
one cell at a time. The family need not enumerate the complete quiet space. -/
theorem worstCost_le_of_columns {n m k : ℕ} (hm : 0 < m) (q : Fin m → Board n)
    (hq : ∀ t, Quiet (q t)) (hcol : ∑ c, columnBound q c ≤ m * k) : worstCost n ≤ k := by
  apply worstCost_le_of_quiet
  intro a
  have hsum : ∑ t, weight (a + q t) ≤ m * k := by
    simp_rw [weight_eq_sum]
    rw [Finset.sum_comm]
    apply le_trans (Finset.sum_le_sum fun c _ => ?_) hcol
    change ∑ t, bitWeight (a c + q t c) ≤ columnBound q c
    rcases binary_cases (a c) with h | h
    · simp [h, columnBound]
    · simp [h, columnBound]
  by_contra! hn
  have hgt : m * k < ∑ t, weight (a + q t) := by
    calc
      m * k = ∑ _t : Fin m, k := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hm⟩⟩)
        (fun t _ => hn (q t) (hq t))
  omega

/-- An involution pairs the movable cells. If every quiet vector is constant on
each pair, and the witness chooses one of them, all translates have the same weight. -/
theorem weight_translate_paired {n : ℕ} (a q : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (hpair : ∀ c, q c ≠ 0 → q (p c) = q c ∧ a (p c) = a c + 1) :
    weight (a + q) = weight a := by
  classical
  let f : Cell n → Cell n := fun c => if q c = 0 then c else p c
  have hf : Function.Involutive f := by
    intro c
    by_cases h : q c = 0
    · simp [f,h]
    · have h' : q (p c) ≠ 0 := (hpair c h).1 ▸ h
      simp [f,h,h',hp c]
  let e := hf.toPerm f
  have he (c : Cell n) : (a + q) c = a (e c) := by
    change a c + q c = a (if q c = 0 then c else p c)
    rcases binary_cases (q c) with h | h
    · simp [h]
    · have hn : q c ≠ 0 := by simp [h]
      simp [h, (hpair c hn).2]
  simp_rw [weight_eq_sum, he]
  exact Equiv.sum_comp e (fun c => bitWeight (a c))

theorem quiet_orthogonal {n : ℕ} {q : Board n} (hq : Quiet q) (z : Board n) :
    q ⬝ᵥ (toggleMatrix n).mulVec z = 0 := by
  have hs : (toggleMatrix n).transpose = toggleMatrix n := by
    funext c d
    simp only [Matrix.transpose_apply, toggleMatrix, Nat.dist_comm d.1.val c.1.val,
      Nat.dist_comm d.2.val c.2.val]
  rw [← hs, Matrix.dotProduct_transpose_mulVec]
  change z ⬝ᵥ (toggleMatrix n).mulVec q = 0
  rw [hq, dotProduct_zero]

def target {n : ℕ} (p : Cell n → Cell n) (i : Cell n) : Board n :=
  if p i = i then Pi.single i 1 else Pi.single i 1 - Pi.single (p i) 1

theorem le_worstCost_of_pairs {n : ℕ} (a : Board n) (p : Cell n → Cell n)
    (hp : Function.Involutive p) (ha : ∀ i, p i ≠ i → a (p i) = a i + 1)
    (z : Cell n → Board n) (hz : ∀ i, (toggleMatrix n).mulVec (z i) = target p i) :
    weight a ≤ worstCost n := by
  apply le_worstCost_of_quiet
  refine ⟨a, fun q hq => ?_⟩
  apply le_of_eq
  symm
  apply weight_translate_paired a q p hp
  intro c hc
  have h := quiet_orthogonal hq (z c)
  rw [hz, target] at h
  by_cases hf : p c = c
  · simp [hf, dotProduct_single] at h
    exact (hc h).elim
  · simp [hf, dotProduct_sub, dotProduct_single] at h
    exact ⟨(sub_eq_zero.mp h).symm, ha c hf⟩

/-- Coordinate index clipped to the finite board. -/
def cellAt (n r s : ℕ) : Finset (Cell n) :=
  if hr : r < n then if hs : s < n then { (⟨r,hr⟩, ⟨s,hs⟩) } else ∅ else ∅

def neighbors {n : ℕ} (c : Cell n) : Finset (Cell n) :=
  {c} ∪ cellAt n (c.1.val+1) c.2.val ∪ cellAt n (c.1.val-1) c.2.val ∪
    cellAt n c.1.val (c.2.val+1) ∪ cellAt n c.1.val (c.2.val-1)

theorem mem_cellAt {n r s : ℕ} (d : Cell n) : d ∈ cellAt n r s ↔ d.1.val = r ∧ d.2.val = s := by
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := d
  simp only [cellAt]
  split_ifs <;> simp_all [Prod.mk.injEq, Fin.ext_iff] <;> omega

theorem mem_neighbors {n : ℕ} (c d : Cell n) :
    d ∈ neighbors c ↔ Nat.dist c.1.val d.1.val + Nat.dist c.2.val d.2.val ≤ 1 := by
  simp only [neighbors, Finset.mem_union, Finset.mem_singleton, mem_cellAt, Prod.ext_iff,
    Fin.ext_iff, Nat.dist]
  omega

theorem mulVec_apply_neighbors {n : ℕ} (a : Board n) (i : Cell n) :
    (toggleMatrix n).mulVec a i = ∑ j ∈ neighbors i, a j := by
  simp only [Matrix.mulVec, dotProduct, toggleMatrix, ← mem_neighbors, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

end LightsOutBridge
