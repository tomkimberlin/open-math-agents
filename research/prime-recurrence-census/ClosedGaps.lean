import CertifiedPrefix
import Anchors

namespace A362527

open OMA.S_oeis_a362527 (a)

/-- A census of consecutive prime pairs wholly contained below the given
cutoff. This weaker endpoint convention suffices for the reported ranges. -/
def ClosedGapBound (L D : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → q ≤ L →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → q ≤ p+D

theorem gapBound_of_anchor {L D r : ℕ} (h : ClosedGapBound L D)
    (hr : r.Prime) (hL : r ≤ L) : GapBound r D := by
  intro p hp hprime
  let q := Nat.find (Nat.exists_infinite_primes (p+1))
  have hq : p < q ∧ q.Prime := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  have hqr : q ≤ r := Nat.find_min' _ ⟨hp,hr⟩
  refine ⟨q, hq.2, hq.1, h p q hprime hq.2 hq.1 (hqr.trans hL) ?_⟩
  intro x hpx hxq hxp
  exact (Nat.not_lt_of_ge (Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨hpx,hxp⟩)) hxq

theorem verified_range_10pow20 (h : ClosedGapBound (10^20) 1724) :
    ∀ n, 1 ≤ n → n ≤ 14142135624 → a n < a (n+1) :=
  parity_transfer (gapBound_of_anchor h anchor100 (by decide))
    (fun n hn hD => strict_prefix n hn (by omega)) (by decide) (by decide)

theorem verified_range_132 (h : ClosedGapBound (132*10^18) 1854) :
    ∀ n, 1 ≤ n → n ≤ 16248076810 → a n < a (n+1) :=
  parity_transfer (gapBound_of_anchor h anchor132 (by decide))
    strict_prefix (by decide) (by decide)

end A362527

#print axioms A362527.verified_range_10pow20
#print axioms A362527.verified_range_132
