import Mathlib

/-! A dyadic bound for exceptions to a prime in both Oppermann intervals,
in terms of the squared lengths of the actual consecutive prime gaps. -/
namespace OMA.OppermannExceptions
open Finset
open scoped BigOperators

/-- The least prime strictly greater than p. -/
noncomputable def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p+1))

theorem prime_next (p : ℕ) : (nextPrime p).Prime := (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2
theorem lt_next (p : ℕ) : p < nextPrime p := (Nat.find_spec (Nat.exists_infinite_primes (p+1))).1
theorem next_le_of_prime {p q : ℕ} (h : p < q) (hq : q.Prime) : nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨h,hq⟩

noncomputable def gap (p : ℕ) : ℕ := nextPrime p - p

def hasPrime (a b : ℕ) : Prop := ∃ p ∈ Ioo a b, Nat.Prime p
instance (a b : ℕ) : Decidable (hasPrime a b) := by unfold hasPrime; infer_instance

def bad (x : ℕ) : Prop := ¬ (hasPrime (x*(x-1)) (x^2) ∧ hasPrime (x^2) (x*(x+1)))
instance (x : ℕ) : Decidable (bad x) := by unfold bad; infer_instance

/-- Choose the left interval when it is empty, and the right interval otherwise. -/
def start (x : ℕ) := if hasPrime (x*(x-1)) (x^2) then x^2 else x*(x-1)

theorem left_add (x : ℕ) : x*(x-1) + x = x^2 := by
  cases x <;> simp [pow_two,Nat.mul_add,Nat.add_mul]

theorem start_bounds (x : ℕ) : x*(x-1) ≤ start x ∧ start x + x ≤ x*(x+1) := by
  have h := left_add x
  have h' : x*(x+1) = x^2+x := by ring
  unfold start
  split <;> omega

theorem empty_window {x : ℕ} (hx : bad x) : ¬ hasPrime (start x) (start x+x) := by
  unfold start
  split <;> rename_i h
  · have h' : ¬hasPrime (x^2) (x*(x+1)) := fun h'' => hx ⟨h,h''⟩
    simpa [Nat.mul_add,pow_two] using h'
  · simpa [left_add] using h

def prior (x : ℕ) : ℕ := Nat.findGreatest Nat.Prime (start x)

theorem two_le_start {x : ℕ} (hx : 2 ≤ x) : 2 ≤ start x := by
  have h : 1 ≤ x-1 := by omega
  have h' : 2*1 ≤ x*(x-1) := Nat.mul_le_mul hx h
  exact h'.trans (start_bounds x).1

theorem prime_prior {x : ℕ} (hx : 2 ≤ x) : (prior x).Prime :=
  Nat.findGreatest_spec (two_le_start hx) Nat.prime_two

theorem prior_le_start (x : ℕ) : prior x ≤ start x := Nat.findGreatest_le _

theorem start_lt_next (x : ℕ) : start x < nextPrime (prior x) := by
  by_contra! h
  have h' : nextPrime (prior x) ≤ prior x := Nat.le_findGreatest h (prime_next _)
  exact (Nat.not_le_of_lt (lt_next _)) h'

theorem window_le_next {x : ℕ} (hx : bad x) : start x + x ≤ nextPrime (prior x) := by
  by_contra! h
  exact empty_window hx ⟨_,mem_Ioo.mpr ⟨start_lt_next x,h⟩,prime_next _⟩

theorem windows_disjoint {x y : ℕ} (h : x < y) : start x + x ≤ start y := by
  calc
    _ ≤ x*(x+1) := (start_bounds x).2
    _ = (x+1)*x := Nat.mul_comm _ _
    _ ≤ y*(y-1) := Nat.mul_le_mul h (by omega)
    _ ≤ _ := (start_bounds y).1

def exceptions (N : ℕ) := (Ico N (2*N)).filter bad

def primesTo (B : ℕ) := (range (B+1)).filter Nat.Prime

/-- Injections are constructed for the sum as the cardinality of a dependent
family of gap squares, one square for each lower prime endpoint. -/
noncomputable def slot (xij : ℕ × (ℕ × ℕ)) : Σ _ : ℕ, ℕ × ℕ :=
  ⟨prior xij.1, start xij.1 + xij.2.1 - prior xij.1, xij.2.2⟩

theorem meanSquare_bound (N : ℕ) (hN : 2 ≤ N) :
    N^2 * (exceptions N).card ≤ ∑ p ∈ primesTo (4*N^2+2*N), (gap p)^2 := by
  let A := exceptions N ×ˢ (range N ×ˢ range N)
  let B := (primesTo (4*N^2+2*N)).sigma fun p => range (gap p) ×ˢ range (gap p)
  have memA {x i j : ℕ} (h : (x,i,j) ∈ A) : (N ≤ x ∧ x < 2*N) ∧ bad x ∧ i < N ∧ j < N := by
    simpa [A,exceptions,and_assoc] using h
  have into : Set.MapsTo slot (A : Set _) (B : Set _) := by
    rintro ⟨x,i,j⟩ h
    obtain ⟨⟨hlo,hhi⟩,hx,hi,hj⟩ := memA h
    have hp := prior_le_start x
    have he := window_le_next hx
    have hraw := (start_bounds x).2
    have hsq : x^2 ≤ (2*N)^2 := Nat.pow_le_pow_left hhi.le _
    have hpmax : prior x ≤ 4*N^2+2*N := by
      have hb : x*(x+1) = x^2+x := by ring
      nlinarith
    change slot (x,i,j) ∈ B
    simp only [slot,B,mem_sigma,primesTo,mem_filter,mem_range,mem_product]
    exact ⟨⟨by omega,prime_prior (hN.trans hlo)⟩,by unfold gap; omega,by unfold gap; omega⟩
  have inj : Set.InjOn slot (A : Set _) := by
    rintro ⟨x,i,j⟩ hx ⟨y,k,l⟩ hy he
    obtain ⟨⟨hNx,_⟩,_,hi,hj⟩ := memA hx
    obtain ⟨⟨hNy,_⟩,_,hk,hl⟩ := memA hy
    have hp : prior x = prior y := congrArg Sigma.fst he
    have he' : (start x+i-prior x,j) = (start y+k-prior y,l) :=
      congrArg (fun t : Σ _ : ℕ, ℕ × ℕ => t.2) he
    have haddr := congrArg Prod.fst he'
    have hlast := congrArg Prod.snd he'
    dsimp only at haddr hlast
    have hpx := prior_le_start x
    have hpy := prior_le_start y
    have hxy : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · have hd := windows_disjoint h
        omega
      · exact h
      · have hd := windows_disjoint h
        omega
    subst y
    simp only [Prod.mk.injEq,true_and]
    omega
  have hb := card_le_card_of_injOn slot into inj
  simpa [A,B,card_sigma,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hb

/-- Every charged gap satisfies the threshold in Järviniemi's Theorem 1.1. -/
theorem charged_gap_large {x : ℕ} (hx : bad x) :
    x ≤ gap (prior x) ∧ prior x ≤ x^2 := by
  have hp := prior_le_start x
  have he := window_le_next hx
  have hl := left_add x
  have hs : start x ≤ x^2 := by unfold start; split <;> omega
  exact ⟨by unfold gap; omega,hp.trans hs⟩

/-- A sharper count summing only the lengths of those prime gaps which are
at least the square root of their lower endpoint. -/
theorem largeGap_bound (N : ℕ) (hN : 2 ≤ N) :
    N * (exceptions N).card ≤
      ∑ p ∈ (primesTo (4*N^2)).filter (fun p => p ≤ (gap p)^2), gap p := by
  let A := exceptions N ×ˢ range N
  let P := (primesTo (4*N^2)).filter (fun p => p ≤ (gap p)^2)
  let B := P.sigma fun p => range (gap p)
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ := fun xi => ⟨prior xi.1, start xi.1 + xi.2 - prior xi.1⟩
  have memA {x i : ℕ} (h : (x,i) ∈ A) : (N ≤ x ∧ x < 2*N) ∧ bad x ∧ i < N := by
    simpa [A,exceptions,and_assoc] using h
  have into : Set.MapsTo f (A : Set _) (B : Set _) := by
    rintro ⟨x,i⟩ h
    obtain ⟨⟨hn,h2n⟩,hx,hi⟩ := memA h
    obtain ⟨hg,hp⟩ := charged_gap_large hx
    have hcut : prior x ≤ (gap (prior x))^2 := hp.trans (Nat.pow_le_pow_left hg _)
    have hmax : prior x ≤ 4*N^2 := by
      calc
        _ ≤ x^2 := hp
        _ ≤ (2*N)^2 := Nat.pow_le_pow_left h2n.le _
        _ = _ := by ring
    have hstart := prior_le_start x
    have hend := window_le_next hx
    change f (x,i) ∈ B
    simp only [f,B,P,primesTo,mem_sigma,mem_filter,mem_range]
    exact ⟨⟨⟨by omega,prime_prior (hN.trans hn)⟩,hcut⟩,by unfold gap; omega⟩
  have inj : Set.InjOn f (A : Set _) := by
    rintro ⟨x,i⟩ hx ⟨y,k⟩ hy he
    obtain ⟨⟨hnx,_⟩,_,hi⟩ := memA hx
    obtain ⟨⟨hny,_⟩,_,hk⟩ := memA hy
    have hp : prior x = prior y := congrArg Sigma.fst he
    have ha : start x+i-prior x = start y+k-prior y :=
      congrArg (fun t : Σ _ : ℕ, ℕ => t.2) he
    have hpx := prior_le_start x
    have hpy := prior_le_start y
    have hxy : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · have hd := windows_disjoint h
        omega
      · exact h
      · have hd := windows_disjoint h
        omega
    subst y
    simp only [Prod.mk.injEq,true_and]
    omega
  have hb := card_le_card_of_injOn f into inj
  simpa [A,B,P,card_sigma,Nat.mul_comm] using hb

end OMA.OppermannExceptions
#print axioms OMA.OppermannExceptions.meanSquare_bound
#print axioms OMA.OppermannExceptions.largeGap_bound
