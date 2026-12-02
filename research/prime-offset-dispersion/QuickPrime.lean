import Mathlib

/-! A small transparent trial-division checker using the square-root bound. -/
namespace PrimeShiftEnergy

def quickPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt-1)).all (fun k => p % (k+2) != 0)

theorem quickPrime_iff (p : ℕ) : quickPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [quickPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne]
  apply and_congr_right
  intro _
  constructor
  · intro h m hm hm'
    have hlt : m-2 < p.sqrt-1 := by omega
    have hv := h (m-2) hlt
    rw [show m-2+2=m by omega] at hv
    exact fun hd => hv (Nat.dvd_iff_mod_eq_zero.mp hd)
  · intro h k hk
    exact fun hz => h (k+2) (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr hz)

end PrimeShiftEnergy
