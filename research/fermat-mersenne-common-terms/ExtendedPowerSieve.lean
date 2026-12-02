import PowerIndexSieve

/-! Three additional proper divisors extend the four-class wheel without
changing its modulus. The exceptional index j=2 is handled in PowerIndexSieve. -/

namespace A281312PowerIndex

open A281312Source

theorem divisor65539 {j : ℕ} (h : j % 15 = 2) : 65539 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

theorem divisor110581 {j : ℕ} (h : j % 72 = 32) : 110581 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

theorem divisor5005261 {j : ℕ} (h : j % 90 = 39) : 5005261 ∣ 2^(4^j)+3 :=
  divisor_of_class h (by decide +kernel) (by decide +kernel)

def extended (j : ℕ) : Prop := covered j ∨ j % 15 = 2 ∨ j % 72 = 32 ∨ j % 90 = 39

instance (j : ℕ) : Decidable (extended j) := by unfold extended; infer_instance

theorem extended_mod (j : ℕ) : extended (j % 2520) ↔ extended j := by
  simp only [extended, covered_mod, Nat.mod_mod_of_dvd j (by decide : 15 ∣ 2520),
    Nat.mod_mod_of_dvd j (by decide : 72 ∣ 2520), Nat.mod_mod_of_dvd j (by decide : 90 ∣ 2520)]

set_option maxRecDepth 10000 in
theorem extended_count : ((Finset.range 2520).filter extended).card = 1476 := by decide +kernel

theorem extended_exponent_composite {j : ℕ} (hj : 3 ≤ j) (h : extended j) : ¬ (2^(4^j)+3).Prime := by
  have he : 4^3 ≤ 4^j := Nat.pow_le_pow_right (by decide) hj
  have hl : 2^64 ≤ 2^(4^j) := Nat.pow_le_pow_right (by decide) he
  rcases h with h|h|h|h
  · exact exponent_composite (by omega) h
  · exact Nat.not_prime_of_dvd_of_lt (divisor65539 h) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (divisor110581 h) (by decide) (by omega)
  · exact Nat.not_prime_of_dvd_of_lt (divisor5005261 h) (by decide) (by omega)

theorem extended_excluded {j : ℕ} (hj : 3 ≤ j) (h : extended j) : ¬ pairAt (4^j) :=
  no_pair_of_exponent (extended_exponent_composite hj h)

/-- A source-compatible common term beyond the four small listed values must
come from an index at least nine in one of the remaining residue classes. -/
theorem surviving_pair {j : ℕ} (hj : 2 ≤ j) (hpair : pairAt (4^j)) :
    9 ≤ j ∧ ¬ extended (j % 2520) := by
  have h9 : 9 ≤ j := by
    by_contra! h
    exact small_exclusion hj (by omega) hpair
  exact ⟨h9, fun h => extended_excluded (by omega) ((extended_mod j).mp h) hpair⟩

theorem surviving_common_term {p : ℕ} (h : p ∈ OMA.S_oeis_a281312.S ∧ A258429 p)
    (hknown : p ∉ ({2,5,17,65537} : Finset ℕ)) :
    ∃ j : ℕ, 9 ≤ j ∧ ¬ extended (j % 2520) ∧ p = 2^2^(4^j)+1 ∧ pairAt (4^j) := by
  obtain ⟨j,hj,hp,hpair⟩ := (further_common_terms p hknown).mp h
  exact ⟨j,(surviving_pair hj hpair).1,(surviving_pair hj hpair).2,hp,hpair⟩

end A281312PowerIndex
