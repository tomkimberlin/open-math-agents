import Conventions

/-! Compatibility of the small-window criterion with the statistical
little-o requirement in the published question. -/

namespace Erdos122Windows

open Finset Filter
open scoped Classical

/-- A function diverging in natural density admits an ordinary nondecreasing
divergent gauge B for which B/f tends to zero in natural density. -/
theorem exists_slow_gauge {f : ℕ → ℕ} (hf : DivergesInDensity f) :
    ∃ B : ℕ → ℕ, Monotone B ∧ Tendsto B atTop atTop ∧
      (∀ n, 2 ≤ B n) ∧ SmallInDensity B f := by
  let T (j : ℕ) := Nat.find (hf (j*j) j)
  have hT (j n : ℕ) (hn : T j ≤ n) :
      j * ((range n).filter (fun t => f t ≤ j*j)).card ≤ n := by
    convert Nat.find_spec (hf (j*j) j) n hn using 3
    ext t
    simp
  let rank (n : ℕ) := Nat.findGreatest (fun j => T j ≤ n) n
  have hmono : Monotone rank := by
    intro n m hnm
    exact Nat.findGreatest_mono (fun _ ht => ht.trans hnm) hnm
  have hlarge (k n : ℕ) (hn : max k (T k) ≤ n) : k ≤ rank n :=
    Nat.le_findGreatest (by omega) (by omega)
  let B (n : ℕ) := max 2 (rank n)
  have hB : Monotone B := fun _ _ h => max_le_max le_rfl (hmono h)
  refine ⟨B,hB,?_,fun _ => le_max_left _ _,?_⟩
  · apply tendsto_atTop.mpr
    intro k
    exact eventually_atTop.mpr ⟨max k (T k), fun n hn => (hlarge k n hn).trans (le_max_right _ _)⟩
  · intro c d
    let k := max (max c d) 2
    refine ⟨max k (T k),fun n hn => ?_⟩
    have hr := hlarge k n hn
    have hkn : k ≤ n := (le_max_left _ _).trans hn
    have htkn : T k ≤ n := (le_max_right _ _).trans hn
    have htr : T (rank n) ≤ n := Nat.findGreatest_spec (P := fun j => T j ≤ n) hkn htkn
    have hc : c ≤ rank n := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
    have hd : d ≤ rank n := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
    have h₂ : 2 ≤ rank n := (le_max_right _ _).trans hr
    have hBn : B n = rank n := max_eq_right h₂
    have sub : (range n).filter (fun x => f x ≤ c*B x) ⊆
        (range n).filter (fun x => f x ≤ rank n * rank n) := by
      intro x hx
      obtain ⟨hx,hf'⟩ := mem_filter.mp hx
      have hb := hB (mem_range.mp hx).le
      rw [hBn] at hb
      exact mem_filter.mpr ⟨hx, hf'.trans (Nat.mul_le_mul hc hb)⟩
    convert (Nat.mul_le_mul hd (card_le_card sub)).trans (hT _ _ htr) using 3 <;>
      first | rfl | (ext t; simp)

theorem small_width_mono {f A B : ℕ → ℕ} (hAB : ∀ x, A x ≤ B x)
    (hB : SmallInDensity B f) : SmallInDensity A f := by
  intro c
  exact densityZero_subset (fun n h => h.trans (Nat.mul_le_mul_left c (hAB n))) (hB c)

/-- A positive, divergence-preserving qualification of the original problem.
The common ceiling H may be chosen below any given nondecreasing divergent
gauge B. Every width in [2,H] satisfies the source's density-smallness
condition and gives unbounded normalized local counts. -/
theorem density_window_criterion (f B : ℕ → ℕ) (hBmono : Monotone B)
    (hB : Tendsto B atTop atTop) (h₂ : ∀ n, 2 ≤ B n) :
    UnboundedFibers f ∧ DivergesInDensity f ↔
    ∃ H : ℕ → ℕ, Monotone H ∧ Tendsto H atTop atTop ∧ (∀ x, 2 ≤ H x ∧ H x ≤ B x) ∧
      ∀ W : ℕ → ℕ, (∀ x, 2 ≤ W x ∧ W x ≤ H x) →
        SmallInDensity W f ∧ Clusters f W := by
  constructor
  · rintro ⟨hf, hdiv⟩
    obtain ⟨D,hDmono,hD,hD₂,hDs⟩ := exists_slow_gauge hdiv
    let C : ℕ → ℕ := fun x => min (B x) (D x)
    have hC : Tendsto C atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [tendsto_atTop.mp hB k, tendsto_atTop.mp hD k] with x hx hx'
      exact le_min hx hx'
    obtain ⟨H,hHmono,hH,hHbounds,hall⟩ := (criterion f C
      (fun _ _ h => min_le_min (hBmono h) (hDmono h)) hC
      (fun n => le_min (h₂ n) (hD₂ n))).mp hf
    refine ⟨H,hHmono,hH,fun x => ⟨(hHbounds x).1,(hHbounds x).2.trans (min_le_left _ _)⟩,?_⟩
    intro W hW
    exact ⟨small_width_mono (fun x => ((hW x).2.trans (hHbounds x).2).trans (min_le_right _ _)) hDs,
      hall W hW⟩
  · rintro ⟨H,_,_,hH,hall⟩
    obtain ⟨hs,hcl⟩ := hall H (fun x => ⟨(hH x).1,le_rfl⟩)
    refine ⟨unbounded_of_clusters hcl, ?_⟩
    intro c
    apply densityZero_subset _ (hs c)
    intro n hn
    have hh : 1 ≤ H n := by have := (hH n).1; omega
    exact hn.trans (by simpa using Nat.mul_le_mul_left c hh)

end Erdos122Windows

#print axioms Erdos122Windows.exists_slow_gauge
#print axioms Erdos122Windows.density_window_criterion
