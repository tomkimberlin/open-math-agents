import SourceCriterion

/-! A periodic obstruction for the extra common terms of OEIS A281312 and
A258429, plus a finite certificate for the first seven candidate indices. -/

namespace A281312PowerIndex

open A281312Source

/-- Iterated modular powering computes the residue of 2^(s^j). -/
def iter (d s : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | j + 1 => (iter d s j ^ s) % d

theorem iter_correct (d s j : ℕ) : iter d s j ≡ 2^(s^j) [MOD d] := by
  induction j with
  | zero => simpa [iter] using Nat.mod_modEq 2 d
  | succ j ih =>
    rw [iter, pow_succ, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow s)

theorem forward (d s a b k : ℕ) (h : iter d s a = iter d s b) :
    iter d s (a+k) = iter d s (b+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact congrArg (fun x : ℕ => (x^s) % d) ih

theorem periodic_at (d m r k : ℕ) (h : iter d 4 (r+m) = iter d 4 r) :
    iter d 4 (r+k*m) = iter d 4 r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (forward d 4 _ _ m ih).trans h

theorem divisor_of_class {j d m r : ℕ} (hclass : j % m = r)
    (hcycle : iter d 4 (r+m) = iter d 4 r)
    (hbase : iter d 4 r + 3 ≡ 0 [MOD d]) : d ∣ 2^(4^j) + 3 := by
  have hrepr : r + j/m*m = j := by rw [← hclass, Nat.mul_comm, Nat.mod_add_div]
  have heq : iter d 4 j = iter d 4 r := hrepr ▸ periodic_at d m r (j/m) hcycle
  apply Nat.dvd_of_mod_eq_zero
  exact ((iter_correct d 4 j).symm.add_right 3).trans (heq ▸ hbase)

theorem divisor19 {j : ℕ} (h : j % 3 = 1) : 19 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

theorem divisor79 {j : ℕ} (h : j % 6 = 5) : 79 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

theorem divisor7549 {j : ℕ} (h : j % 36 = 12) : 7549 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

theorem divisor53773 {j : ℕ} (h : j % 280 = 198) : 53773 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

def covered (j : ℕ) : Prop :=
  j % 3 = 1 ∨ j % 6 = 5 ∨ j % 36 = 12 ∨ j % 280 = 198

instance (j : ℕ) : Decidable (covered j) := by unfold covered; infer_instance

theorem covered_mod (j : ℕ) : covered (j % 2520) ↔ covered j := by
  simp only [covered, Nat.mod_mod_of_dvd j (by decide : 3 ∣ 2520),
    Nat.mod_mod_of_dvd j (by decide : 6 ∣ 2520), Nat.mod_mod_of_dvd j (by decide : 36 ∣ 2520),
    Nat.mod_mod_of_dvd j (by decide : 280 ∣ 2520)]

set_option maxRecDepth 10000 in
theorem class_count : ((Finset.range 2520).filter covered).card = 1336 := by decide +kernel

theorem exponent_composite {j : ℕ} (hj : 2 ≤ j) (h : covered j) : ¬ (2^(4^j)+3).Prime := by
  have he : 4^2 ≤ 4^j := Nat.pow_le_pow_right (by decide) hj
  have hmin : 65536 ≤ 2^(4^j) :=
    (show (65536 : ℕ) = 2^(4^2) by decide) ▸ Nat.pow_le_pow_right (by decide) he
  rcases h with h|h|h|h
  · exact Nat.not_prime_of_dvd_of_lt (divisor19 h) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (divisor79 h) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (divisor7549 h) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (divisor53773 h) (by decide) (by omega)

theorem no_pair_of_exponent {j : ℕ} (h : ¬ (2^(4^j)+3).Prime) : ¬ pairAt (4^j) := by
  intro hp
  apply h
  have hn : 2^(4^j)+3 ≠ 1 := ne_of_gt (lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_add_left 3 _))
  exact (Nat.prime_of_pow_sub_one_prime hn hp.2).2

theorem excluded_class {j : ℕ} (hj : 2 ≤ j) (h : covered j) : ¬ pairAt (4^j) :=
  no_pair_of_exponent (exponent_composite hj h)

/-- A factor of 2^(2^t)+1 certified by modular squaring. -/
theorem fermat_factor {t d : ℕ} (h : iter d 2 t + 1 ≡ 0 [MOD d]) : d ∣ 2^(2^t)+1 :=
  Nat.dvd_of_mod_eq_zero (((iter_correct d 2 t).symm.add_right 1).trans h)

theorem fermat_not_prime {t d q : ℕ} (hd : 1 < d) (hbound : d < 2^q) (hq : q ≤ 2^t)
    (h : iter d 2 t + 1 ≡ 0 [MOD d]) : ¬ (2^(2^t)+1).Prime := by
  have hh : 2^q ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) hq
  exact Nat.not_prime_of_dvd_of_lt (fermat_factor h) hd (by omega)

/-- J. L. Selfridge (1953), and G. B. Gostin (1986), respectively.
The divisibility checks here are independent of primality of the proper factors. -/
theorem no_pair_2 : ¬ pairAt (4^2) := by
  rw [show (4 : ℕ)^2 = 16 by decide]
  intro hp
  exact fermat_not_prime (t := 16) (d := 825753601) (q := 32)
    (by decide) (by decide) (by decide) (by decide +kernel) hp.1

theorem no_pair_3 : ¬ pairAt (4^3) := by
  rw [show (4 : ℕ)^3 = 64 by decide]
  intro hp
  exact fermat_not_prime (t := 64) (d := 2634732075339197803231444993) (q := 96)
    (by decide) (by decide) (by decide) (by decide +kernel) hp.1

theorem no_pair_8 : ¬ pairAt (4^8) := by
  apply no_pair_of_exponent
  have hd : 4269217 ∣ 2^(4^8)+3 :=
    Nat.dvd_of_mod_eq_zero (((iter_correct 4269217 4 8).symm.add_right 3).trans
      (by decide +kernel : iter 4269217 4 8 + 3 ≡ 0 [MOD 4269217]))
  have hh : 2^23 ≤ 2^(4^8) := Nat.pow_le_pow_right (by decide) (by decide)
  exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by omega)

/-- For E = 2^t+3, a failed base-two Fermat congruence follows from the
shorter iterative identity 2^(E-1) = 4 · 2^(2^t). -/
theorem fermat_witness {t : ℕ} (cop : Nat.Coprime 2 (2^t+3))
    (bad : ¬ 4 * iter (2^t+3) 2 t ≡ 1 [MOD 2^t+3]) : ¬ (2^t+3).Prime := by
  intro hp
  apply bad
  have h := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at h
  have he : ((2 : ℕ)^t+3)-1 = 2^t+2 := by rw [Nat.add_sub_assoc (by decide : 1 ≤ 3)]
  rw [he, pow_add] at h
  calc
    _ ≡ 4*2^(2^t) [MOD 2^t+3] := (iter_correct _ 2 t).mul_left 4
    _ = 2^(2^t)*2^2 := by ring
    _ ≡ 1 [MOD 2^t+3] := h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem no_pair_6 : ¬ pairAt (4^6) := by
  apply no_pair_of_exponent
  apply fermat_witness (by decide +kernel)
  decide +kernel

theorem small_exclusion {j : ℕ} (lo : 2 ≤ j) (hi : j ≤ 8) : ¬ pairAt (4^j) := by
  interval_cases j
  · exact no_pair_2
  · exact no_pair_3
  · exact excluded_class (by decide) (by decide)
  · exact excluded_class (by decide) (by decide)
  · exact no_pair_6
  · exact excluded_class (by decide) (by decide)
  · exact no_pair_8

end A281312PowerIndex
