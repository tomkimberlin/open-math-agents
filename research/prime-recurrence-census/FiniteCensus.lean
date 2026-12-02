import OMAReductions.R_oeis_a362527_R1
import BoundedPrime

/-! A certificate checker for finite parts of the greedy prime sequence and a
transfer from an independently measured maximum prime gap. -/
open OMA.S_oeis_a362527 (a)
open OMA.R_oeis_a362527_R1 (step inv sup_eq bdd)

namespace A362527

def checkStep (n p q : ℕ) : Bool :=
  (decide (p < q ∧ q ≤ p+n) && primeBit q) &&
    (List.range (p+n-q)).all fun j => !primeBit (q+j+1)

theorem checkStep_sound {n p q : ℕ} (hn : 1 ≤ n) (hp : a n = p) (h : checkStep n p q) :
    a n < a (n+1) ∧ a (n+1) = q := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, primeBit_iff, List.mem_range] at h
  obtain ⟨⟨⟨hpq,hqB⟩,hq⟩, hcomp⟩ := h
  have heq : a (n+1) = q := by
    rw [step n hn, hp]
    refine sup_eq _ _ hq hqB ?_
    intro r hr hle
    by_contra! hgt
    have hcmp := hcomp (r-q-1) (by omega)
    rw [show q+(r-q-1)+1 = r by omega] at hcmp
    exact hcmp ((primeBit_iff r).mpr hr)
  exact ⟨by simpa only [hp, heq] using hpq, heq⟩

def checkList (n p : ℕ) (qs : List ℕ) : Bool :=
  match qs with
  | [] => true
  | q :: rest => checkStep n p q && checkList (n+1) q rest

theorem checkList_sound {n p : ℕ} {qs : List ℕ} (hn : 1 ≤ n) (hp : a n = p)
    (h : checkList n p qs) :
    ∀ t, n ≤ t → t < n + qs.length → a t < a (t+1) := by
  induction qs generalizing n p with
  | nil => simp; omega
  | cons q rest ih =>
    simp only [checkList, Bool.and_eq_true] at h
    obtain ⟨hi,hs⟩ := checkStep_sound hn hp h.1
    intro t hnt ht
    by_cases htn : t = n
    · simpa only [htn] using hi
    · apply ih (n := n+1) (p := q) (by omega) hs h.2 t (by omega)
      simp only [List.length_cons] at ht
      omega

def lastTerm (p : ℕ) : List ℕ → ℕ
  | [] => p
  | q :: qs => lastTerm q qs

def Segment (lo hi p q : ℕ) : Prop :=
  a lo = p → a hi = q ∧ ∀ t, lo ≤ t → t < hi → a t < a (t+1)

theorem segment_of_check {n p : ℕ} {qs : List ℕ} (hn : 1 ≤ n) (h : checkList n p qs) :
    Segment n (n+qs.length) p (lastTerm p qs) := by
  intro hp
  refine ⟨?_, checkList_sound hn hp h⟩
  induction qs generalizing n p with
  | nil => simpa [lastTerm] using hp
  | cons q qs ih =>
    simp only [checkList, Bool.and_eq_true] at h
    obtain ⟨_,heq⟩ := checkStep_sound hn hp h.1
    simpa [lastTerm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      ih (by omega : 1 ≤ n+1) h.2 heq

theorem Segment.join {lo mid hi a₁ a₂ a₃ : ℕ}
    (h : Segment lo mid a₁ a₂) (h' : Segment mid hi a₂ a₃) : Segment lo hi a₁ a₃ := by
  intro hp
  obtain ⟨hm,hleft⟩ := h hp
  obtain ⟨he,hright⟩ := h' hm
  exact ⟨he, fun t h1 h2 => if ht : t < mid then hleft t h1 ht else hright t (by omega) h2⟩

/-- At a positive stage a prime in the next n integers enforces strict growth. -/
theorem grow_of_prime {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hlt : a n < q) (hle : q ≤ a n + n) : a n < a (n+1) := by
  rw [step n hn]
  exact hlt.trans_le (le_csSup (bdd _) ⟨hq,hle⟩)

/-- Every prime smaller than L has a later prime within D. Equivalent for prime
inputs to bounding each consecutive-prime gap whose lower endpoint is below L. -/
def GapBound (L D : ℕ) : Prop :=
  ∀ p < L, p.Prime → ∃ q, q.Prime ∧ p < q ∧ q ≤ p+D

theorem finite_transfer {L D n : ℕ} (h : GapBound L D) (hn : 1 ≤ n) (hD : D ≤ n)
    (hL : n*n + 4 < 2*L+n) : a n < a (n+1) := by
  obtain ⟨hprime, hsize⟩ := inv n hn
  obtain ⟨q,hq,hle,hgap⟩ := h (a n) (by omega) hprime
  exact grow_of_prime hn hq hle (by omega)

theorem strict_to_of_prefix {L D N : ℕ} (h : GapBound L D)
    (base : ∀ n, 1 ≤ n → n < D → a n < a (n+1)) (hN : N*N+4 < 2*L+N) :
    ∀ n, 1 ≤ n → n ≤ N → a n < a (n+1) := by
  intro n hn hle
  by_cases hD : n < D
  · exact base n hn hD
  · apply finite_transfer h hn (by omega)
    rcases Nat.exists_eq_add_of_le hle with ⟨d,rfl⟩
    nlinarith [Nat.mul_le_mul_left d hn]

end A362527

#print axioms A362527.checkList_sound
#print axioms A362527.strict_to_of_prefix
