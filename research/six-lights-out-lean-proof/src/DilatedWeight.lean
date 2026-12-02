import PackedLower

/-! Separate the original bits by 10-bit lanes. XOR still tracks board addition,
and reducing the resulting natural modulo 1023 counts the bits modulo 1023. -/
namespace LightsOutBridge
open OMA.S_oeis_a353071

def dilate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, b => b % 2 + 1024 * dilate k (b/2)

private theorem xor_lanes (a b : ℕ) {u v : ℕ} (hu : u < 1024) (hv : v < 1024) :
    (u + 1024 * a) ^^^ (v + 1024 * b) = (u ^^^ v) + 1024 * (a ^^^ b) := by
  let z := (u + 1024*a) ^^^ (v + 1024*b)
  have h₁ : z % 1024 = u ^^^ v := by
    change (_ ^^^ _) % 2^10 = _
    rw [Nat.xor_mod_two_pow]
    norm_num [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  have h₂ : z / 1024 = a ^^^ b := by
    change (_ ^^^ _) / 2^10 = _
    rw [Nat.xor_div_two_pow]
    norm_num [Nat.add_mul_div_left, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv]
  simpa only [h₁, h₂] using (Nat.mod_add_div z 1024).symm

theorem dilate_xor (k a b : ℕ) : dilate k (a ^^^ b) = dilate k a ^^^ dilate k b := by
  induction k generalizing a b with
  | zero => simp [dilate]
  | succ k ih =>
    rw [dilate, dilate, dilate, xor_lanes _ _ (u := a % 2) (v := b % 2) (by omega) (by omega),
      Nat.xor_div_two, ih]
    exact congrArg (· + _) (Nat.xor_mod_two_pow (n := 1))

private theorem lowCount_succ (k b : ℕ) : lowCount (k+1) b = b%2 + lowCount k (b/2) := by
  rw [show k+1=1+k by omega, lowCount, Finset.sum_range_add]
  simp only [Finset.sum_range_one, Nat.testBit_zero, lowCount]
  have hr : (decide (b%2=1)).toNat = b%2 := by
    by_cases h : b%2=1
    · simp [h]
    · have h0 : b%2=0 := by omega
      simp [h0]
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm, Nat.testBit_succ]

theorem dilate_modEq (k b : ℕ) : dilate k b ≡ lowCount k b [MOD 1023] := by
  induction k generalizing b with
  | zero => simp [dilate, lowCount, Nat.ModEq]
  | succ k ih =>
    rw [dilate, lowCount_succ]
    simpa only [one_mul] using
      (Nat.ModEq.refl (b%2)).add ((show 1024 ≡ 1 [MOD 1023] by decide).mul (ih (b/2)))

def allResidues (k : ℕ) : {d : ℕ} → (Fin d → ℕ) → ℕ → Bool
  | 0, _, b => decide (k ≤ b % 1023)
  | d+1, m, b =>
    allResidues k (d := d) (fun i => m i.succ) b &&
    allResidues k (d := d) (fun i => m i.succ) (b ^^^ m 0)

theorem heavy_of_residues {w k d : ℕ} (m : Fin d → ℕ) (b : ℕ)
    (h : allResidues k (fun i => dilate w (m i)) (dilate w b) = true) :
    allHeavy w k m b = true := by
  induction d generalizing b with
  | zero =>
    apply decide_eq_true
    exact (of_decide_eq_true h : k ≤ dilate w b % 1023) |>.trans <| by
      rw [show dilate w b % 1023 = lowCount w b % 1023 from dilate_modEq w b, packedWeight_eq]
      exact Nat.mod_le _ _
  | succ d ih =>
    apply Bool.and_eq_true_iff.mpr
    have hh := Bool.and_eq_true_iff.mp h
    refine ⟨ih _ _ hh.1, ih _ _ ?_⟩
    simpa only [dilate_xor] using hh.2

end LightsOutBridge
