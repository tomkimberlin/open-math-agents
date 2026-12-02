import FiniteCensus

/-! The terms after the initial 2 are odd. This saves one unit in the
quadratic budget every two transitions. -/

namespace A362527

open OMA.S_oeis_a362527 (a)
open OMA.R_oeis_a362527_R1 (a2 a3 mem inv)

theorem term_odd {n : ℕ} (hn : 2 ≤ n) : Odd (a n) := by
  have hge : 3 ≤ a n := by
    induction n, hn using Nat.le_induction with
    | base => rw [a2]
    | succ n hn ih =>
      exact ih.trans (mem n (by omega) (inv n (by omega)).1).2.2
  exact (inv n (by omega)).1.odd_of_ne_two (by omega)

theorem paired_step {n : ℕ} (hn : 2 ≤ n) : a (n+2) ≤ a n + 2*n := by
  have h₁ := (mem n (by omega) (inv n (by omega)).1).2.1
  have h₂ := (mem (n+1) (by omega) (inv (n+1) (by omega)).1).2.1
  change a (n+2) ≤ a (n+1)+(n+1) at h₂
  obtain ⟨u,hu⟩ := term_odd hn
  obtain ⟨v,hv⟩ := term_odd (n := n+2) (by omega)
  omega

theorem parity_budget {n : ℕ} (hn : 2 ≤ n) : 2*a n + 2*n ≤ n*n + 7 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
  induction k using Nat.twoStepInduction with
  | zero => norm_num [a2]
  | one => norm_num [a3]
  | more k h _ =>
    have hp := paired_step (n := k+2) (by omega)
    specialize h (by omega)
    nlinarith

theorem parity_transfer {L D N : ℕ} (h : GapBound L D)
    (base : ∀ n, 1 ≤ n → n < D → a n < a (n+1)) (hd : 2 ≤ D)
    (hN : N*N+7 < 2*L+2*N) :
    ∀ n, 1 ≤ n → n ≤ N → a n < a (n+1) := by
  intro n hn hle
  by_cases hD : n < D
  · exact base n hn hD
  · have hn₂ : 2 ≤ n := by omega
    have hnum : n*n+7 < 2*L+2*n := by
      rcases Nat.exists_eq_add_of_le hle with ⟨d,rfl⟩
      nlinarith [Nat.mul_le_mul_left d hn₂]
    have hx := parity_budget hn₂
    obtain ⟨q,hprime,hu,hv⟩ := h (a n) (by omega) (inv n hn).1
    exact grow_of_prime hn hprime hu (by omega)

end A362527

#print axioms A362527.parity_budget
#print axioms A362527.parity_transfer
