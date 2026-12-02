import Coverage
import Mathlib.NumberTheory.Chebyshev

/-! The cumulative count of the actual prime-minus-index offsets is squeezed
between counts of primes. The upper bound uses Chebyshev's estimate on the pin. -/
namespace PrimeShiftAggregate
noncomputable section
open Filter
open scoped Topology

/-- Both indices of the repeated offset 1 count. -/
def offsetIndices (x : ℕ) : Finset ℕ := (Finset.Icc 1 (x+1)).filter fun t => offset t ≤ x
def F (x : ℕ) : ℕ := (offsetIndices x).card

theorem index_le_offset_succ {t : ℕ} (ht : 0<t) : t ≤ offset t + 1 := by
  by_cases h : 2≤t
  · have hb := offset_tail_strict.add_le_nat (t-2) 0
    change t-2 + offset (0+2) ≤ offset (t-2+0+2) at hb
    simp only [Nat.zero_add, Nat.add_zero, Nat.sub_add_cancel h, offset_two] at hb
    omega
  · omega

theorem mem_offsetIndices {x t : ℕ} : t ∈ offsetIndices x ↔ 1≤t ∧ offset t≤x := by
  simp only [offsetIndices,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · tauto
  · rintro ⟨ht,hx⟩
    exact ⟨⟨ht,(index_le_offset_succ ht).trans (by omega)⟩,hx⟩

theorem offset_mono {a b : ℕ} (ha : 1≤a) (hab : a≤b) : offset a≤offset b := by
  by_cases h : a=1
  · rw [h,offset_one]
    exact offset_pos (ha.trans hab)
  · have h₂ : 2≤a := by omega
    have h₂' : 2≤b := by omega
    have hh := offset_tail_strict.monotone (show a-2≤b-2 by omega)
    simpa only [Nat.sub_add_cancel h₂,Nat.sub_add_cancel h₂'] using hh

theorem rank_le_F {t x : ℕ} (ht : t ∈ offsetIndices x) : t ≤ F x := by
  obtain ⟨h1,h2⟩ := mem_offsetIndices.mp ht
  have hh : Finset.Icc 1 t ⊆ offsetIndices x := by
    intro a ha
    obtain ⟨ha₁,hat⟩ := Finset.mem_Icc.mp ha
    exact mem_offsetIndices.mpr ⟨ha₁,(offset_mono ha₁ hat).trans h2⟩
  simpa [F] using Finset.card_le_card hh

theorem primeCounting_le_F (x : ℕ) : Nat.primeCounting (x+1) ≤ F x := by
  unfold F
  rw [← Finset.card_range (Nat.primeCounting (x+1))]
  apply Finset.card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    change i+1 ∈ offsetIndices x
    have hh : i < Nat.count Nat.Prime (x+1+1) := Finset.mem_range.mp hi
    have hn : Nat.nth Nat.Prime i < x+1+1 := Nat.nth_lt_of_lt_count hh
    apply mem_offsetIndices.mpr
    refine ⟨by omega,?_⟩
    change Nat.nth Nat.Prime ((i+1)-1) - (i+1) ≤ x
    rw [Nat.add_sub_cancel]
    omega
  · intro a _ b _ he
    exact Nat.add_right_cancel he

theorem prime_rank {t : ℕ} (ht : 1≤t) :
    Nat.primeCounting (Nat.nth Nat.Prime (t-1)) = t := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (t-1)+1) = t
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

/-- A quantitative version with an explicit threshold for the density bound. -/
theorem F_upper_of_density {C : ℝ} (hC : 1<C) {T x : ℕ} (hx : T≤x)
    (hd : ∀ p : ℕ, T≤p → C * Nat.primeCounting p ≤ (C-1)*p) :
    F x ≤ Nat.primeCounting ⌊C*x⌋₊ := by
  have incl : offsetIndices x ⊆ Finset.Icc 1 (Nat.primeCounting ⌊C*x⌋₊) := by
    intro t ht
    obtain ⟨ht₁,htx⟩ := mem_offsetIndices.mp ht
    let p := Nat.nth Nat.Prime (t-1)
    have rank : Nat.primeCounting p = t := prime_rank ht₁
    obtain ⟨hC₀,hC₁⟩ : 0≤C ∧ 1≤C := by constructor <;> linarith
    have hp : (p:ℝ) ≤ C*x := by
      by_cases hTp : T≤p
      · have hd' := hd p hTp
        rw [rank] at hd'
        have hp₁ := Nat.add_two_le_nth_prime (t-1)
        have hep : p = t+offset t := by dsimp [p,offset]; omega
        have hp' : (p:ℝ) = (t:ℝ) + (offset t:ℕ) := by exact_mod_cast hep
        rw [hp'] at hd' ⊢
        calc
          _ ≤ C*(offset t:ℕ) := by nlinarith
          _ ≤ C*x := mul_le_mul_of_nonneg_left (by exact_mod_cast htx) hC₀
      · have ph : (p:ℝ) ≤ x := by exact_mod_cast (show p≤x by omega)
        exact ph.trans ((le_mul_iff_one_le_left (by exact_mod_cast (show 0<x by omega) : (0:ℝ)<x)).mpr hC₁)
    exact Finset.mem_Icc.mpr ⟨ht₁,rank ▸ Nat.monotone_primeCounting (Nat.le_floor hp)⟩
  simpa [F] using Finset.card_le_card incl

/-- The pinned Chebyshev upper bound suffices for zero density of the primes. -/
theorem prime_density (ε : ℝ) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop, (Nat.primeCounting p : ℝ) ≤ ε*p := by
  have ch := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have lg := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((Real.log 4+1)/ε)
  filter_upwards [ch,lg,eventually_ge_atTop (2:ℕ)] with p hpi hlog hp
  simp only [Nat.floor_natCast] at hpi
  change (Real.log 4+1)/ε ≤ Real.log p at hlog
  have hpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  apply hpi.trans ((div_le_iff₀ hpos).mpr ?_)
  have hh := (div_le_iff₀ he).mp hlog
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) p)]

theorem F_eventually_le_primeCounting {C : ℝ} (hC : 1<C) :
    ∀ᶠ x : ℕ in atTop, F x ≤ Nat.primeCounting ⌊C*x⌋₊ := by
  have hc₀ : 0<C := by linarith
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_density ((C-1)/C) (by positivity))
  filter_upwards [eventually_ge_atTop T] with x hx
  apply F_upper_of_density hC hx
  intro p hp
  calc
    _ ≤ C*(((C-1)/C)*p) := mul_le_mul_of_nonneg_left (hT p hp) hc₀.le
    _ = _ := by field_simp

theorem F_four_lt : ∀ᶠ n : ℕ in atTop, F (4*n)<n := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (F_eventually_le_primeCounting (C := 2) (by norm_num))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (prime_density (1/16) (by norm_num))
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B,eventually_gt_atTop 0] with n ha hb hn
  have h₁ := hA (4*n) (by omega)
  have h₂ := hB (8*n) (by omega)
  have hcast : (2:ℝ)*((4*n:ℕ):ℝ) = ((8*n:ℕ):ℝ) := by push_cast; ring
  rw [hcast,Nat.floor_natCast] at h₁
  have hreal : (F (4*n):ℝ) ≤ Nat.primeCounting (8*n) := by exact_mod_cast h₁
  have hpos : 0<(n:ℝ) := by exact_mod_cast hn
  push_cast at h₂
  exact_mod_cast (show (F (4*n):ℝ)<n by linarith)

theorem D_eq_all_of_F_lt {n : ℕ} (h : F (4*n)<n) : D n = offsetIndices (4*n) := by
  ext t
  rw [mem_offsetIndices]
  simp only [D,Finset.mem_filter,Finset.mem_Ico]
  constructor
  · tauto
  · rintro ⟨ht,ho⟩
    exact ⟨⟨ht,(rank_le_F (mem_offsetIndices.mpr ⟨ht,ho⟩)).trans_lt h⟩,ho⟩

theorem eventually_D_card : ∀ᶠ n : ℕ in atTop, (D n).card = F (4*n) :=
  F_four_lt.mono fun _ hn => congrArg Finset.card (D_eq_all_of_F_lt hn)

end
end PrimeShiftAggregate
