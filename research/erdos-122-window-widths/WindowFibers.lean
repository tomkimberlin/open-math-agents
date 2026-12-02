import Mathlib

/-!
# A nondegenerate window criterion related to Erdős problem 122

A single sufficiently slowly growing ceiling controls *all* the integer
window widths between two and that ceiling. The criterion is unbounded
multiplicity of the integer map n ↦ n + f(n).
-/

namespace Erdos122Windows

open Finset Filter
open scoped Classical

def fiber (f : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Icc 1 t).filter fun n => n + f n = t

def window (f : ℕ → ℕ) (x w : ℕ) : Finset ℕ :=
  (Icc 1 (x+w)).filter fun n => x < n + f n ∧ n + f n < x+w

/-- Divergence of the normalized open-window counts along a subsequence. -/
def Clusters (f W : ℕ → ℕ) : Prop :=
  ∀ K X : ℕ, ∃ x ≥ X, K * W x < (window f x (W x)).card

def UnboundedFibers (f : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ t, M ≤ (fiber f t).card

/-- Every point fiber just after the left endpoint contributes to each
integer window of width at least two. -/
theorem fiber_subset {f : ℕ → ℕ} {x w : ℕ} (hw : 2 ≤ w) :
    fiber f (x+1) ⊆ window f x w := by
  intro n hn
  simp only [fiber, window, mem_filter, mem_Icc] at hn ⊢
  omega

/-- A uniform upper bound on point multiplicities bounds every window count. -/
theorem window_le {f : ℕ → ℕ} {C : ℕ} (hC : ∀ t, (fiber f t).card ≤ C) (x w : ℕ) :
    (window f x w).card ≤ w*C := by
  have sub : window f x w ⊆ (Ioo x (x+w)).biUnion (fiber f) := by
    intro n hn
    simp only [window, mem_filter, mem_Icc] at hn
    exact mem_biUnion.mpr ⟨n+f n, mem_Ioo.mpr hn.2, by simp [fiber, hn.1.1]⟩
  calc
    _ ≤ ((Ioo x (x+w)).biUnion (fiber f)).card := card_le_card sub
    _ ≤ ∑ t ∈ Ioo x (x+w), (fiber f t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ Ioo x (x+w), C := sum_le_sum (fun t _ => hC t)
    _ ≤ w*C := by
      simp only [sum_const, smul_eq_mul, Nat.card_Ioo]
      exact Nat.mul_le_mul_right _ (by omega)

def running (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  (range (x+1)).sup fun t => (fiber f t).card

theorem running_mono (f : ℕ → ℕ) : Monotone (running f) := by
  intro x y hxy
  apply Finset.sup_mono
  exact range_mono (by omega)

theorem le_running (f : ℕ → ℕ) (t x : ℕ) (ht : t ≤ x) : (fiber f t).card ≤ running f x :=
  le_sup (f := fun i => (fiber f i).card) (mem_range.mpr (by omega))

def ceiling (f B : ℕ → ℕ) (x : ℕ) : ℕ :=
  min (B x) (2 + (running f x).sqrt)

theorem ceiling_mono (f : ℕ → ℕ) {B : ℕ → ℕ} (hB : Monotone B) :
    Monotone (ceiling f B) := by
  intro x y hxy
  exact min_le_min (hB hxy) (Nat.add_le_add_left (Nat.sqrt_le_sqrt (running_mono f hxy)) _)

theorem ceiling_grows {f B : ℕ → ℕ} (hf : UnboundedFibers f) (hB : Tendsto B atTop atTop) :
    Tendsto (ceiling f B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  obtain ⟨z,hz⟩ := hf (k^2)
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hB k)
  refine eventually_atTop.mpr ⟨max z x₀, fun x hx => ?_⟩
  have h := Nat.sqrt_le_sqrt (hz.trans (le_running f z x (by omega)))
  simp only [pow_two, Nat.sqrt_eq] at h
  exact le_min (h₀ x (by omega)) (by omega)

/-- Unbounded fibers give simultaneous clustering for every integer width
under the chosen ceiling, with arbitrarily far witnesses and no regularity
restriction on the particular test width W. -/
theorem clusters_under_ceiling {f B W : ℕ → ℕ} (hf : UnboundedFibers f)
    (h₂ : ∀ x, 2 ≤ W x) (hW : ∀ x, W x ≤ ceiling f B x) : Clusters f W := by
  intro K X
  let d := max (K+3) (running f (X+1)+2)
  let m := Nat.find (hf (d^2))
  have hbig : d^2 ≤ (fiber f m).card := Nat.find_spec (hf (d^2))
  have hdK : K+3 ≤ d := le_max_left _ _
  have hdX : running f (X+1)+2 ≤ d := le_max_right _ _
  have hdm : X+1 < m := by
    by_contra! he
    have h := le_running f m (X+1) he
    nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ d by omega)]
  let x := m-1
  have hxm : x+1 = m := by dsimp [x]; omega
  have hsmall : running f x ≤ d^2 := by
    apply Finset.sup_le
    intro z hz
    have hzm : z < m := by rw [← hxm]; exact mem_range.mp hz
    have hprev := Nat.find_min (hf (d^2)) (show z < Nat.find (hf (d^2)) from hzm)
    omega
  have hs := Nat.sqrt_le_sqrt hsmall
  simp only [pow_two, Nat.sqrt_eq] at hs
  have hwidth := (hW x).trans (min_le_right _ _)
  have hmass := card_le_card (fiber_subset (f := f) (x := x) (h₂ x))
  rw [hxm] at hmass
  have hK : K*(W x) ≤ K*(d+2) := Nat.mul_le_mul_left _ (by omega)
  have hineq : K*(d+2) < d^2 := by
    have hprod := Nat.mul_le_mul_right (d+2) hdK
    nlinarith
  exact ⟨x, by omega, hK.trans_lt (hineq.trans_le (hbig.trans hmass))⟩

theorem unbounded_of_clusters {f W : ℕ → ℕ} (h : Clusters f W) : UnboundedFibers f := by
  by_contra! hbounded
  unfold UnboundedFibers at hbounded
  push Not at hbounded
  obtain ⟨C,hC⟩ := hbounded
  obtain ⟨x,_,hx⟩ := h C 0
  have hupper := window_le (fun t => (hC t).le) x (W x)
  rw [Nat.mul_comm] at hx
  exact (not_lt_of_ge hupper hx)

/-- The external gauge B can be chosen in advance. Testing only nondecreasing
divergent widths gives the same equivalence, by testing the ceiling itself. -/
theorem criterion (f B : ℕ → ℕ) (hmono : Monotone B) (hB : Tendsto B atTop atTop)
    (h₂ : ∀ x, 2 ≤ B x) : UnboundedFibers f ↔
    ∃ H : ℕ → ℕ, Monotone H ∧ Tendsto H atTop atTop ∧ (∀ x, 2 ≤ H x ∧ H x ≤ B x) ∧
      ∀ W : ℕ → ℕ, (∀ x, 2 ≤ W x ∧ W x ≤ H x) → Clusters f W := by
  constructor
  · intro hf
    exact ⟨ceiling f B, ceiling_mono f hmono, ceiling_grows hf hB,
      fun x => ⟨le_min (h₂ x) (by omega), min_le_left _ _⟩,
      fun W hw => clusters_under_ceiling hf (fun x => (hw x).1) (fun x => (hw x).2)⟩
  · rintro ⟨H,_,_,hH,h⟩
    exact unbounded_of_clusters (h H (fun x => ⟨(hH x).1,le_rfl⟩))

end Erdos122Windows

#print axioms Erdos122Windows.criterion
