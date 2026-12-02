import Mathlib

/-! An aggregate theorem for the actual translated offsets in
OeisA234694.conjecture_1.R2.H3. Indices 1 and 2 remain separate. -/
namespace PrimeShiftAggregate

noncomputable section

open scoped BigOperators

def offset (t : ℕ) : ℕ := Nat.nth Nat.Prime (t-1) - t
abbrev Good (p : ℕ) : Prop :=
  p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p-1) - p + 1)

def D (n : ℕ) : Finset ℕ := (Finset.Ico 1 n).filter fun t => offset t ≤ 4*n
def G (n : ℕ) : Finset ℕ := (Finset.Ioc n (5*n)).filter Good
def W (n : ℕ) : Finset ℕ := (D n).filter fun t => n + offset t ∈ G n

def small (N : ℕ) : Finset ℕ := (Finset.Ico 1 N).filter fun t => offset t ≤ N / 2
def core (N : ℕ) : Finset ℕ := (Finset.Ioc (N + N/2) (2*N)).filter Good
def covered (N : ℕ) : Finset ℕ := (Finset.Ioo N (2*N)).filter fun n => (W n).Nonempty

theorem offset_pos {t : ℕ} (ht : 1 ≤ t) : 0 < offset t := by
  have h := Nat.add_two_le_nth_prime (t-1)
  unfold offset
  omega

theorem offset_tail_strict : StrictMono (fun i => offset (i+2)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hl := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show i+1 < i+2 by omega)
  change Nat.nth Nat.Prime (i+1) < Nat.nth Nat.Prime (i+2) at hl
  have h1 := Nat.add_two_le_nth_prime (i+1)
  have h2 := Nat.add_two_le_nth_prime (i+2)
  obtain ⟨a,ha⟩ := (Nat.prime_nth_prime (i+1)).odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := (Nat.prime_nth_prime (i+2)).odd_of_ne_two (by omega)
  simp only [offset]
  have e₁ : i+2-1 = i+1 := by omega
  have e₂ : i+1+2-1 = i+2 := by omega
  rw [e₁,e₂]
  rw [ha,hb] at hl ⊢
  omega

theorem count_small (N : ℕ) : Nat.primeCounting (N/2+1) ≤ (small N).card := by
  rw [← Finset.card_range (Nat.primeCounting (N/2+1))]
  apply Finset.card_le_card_of_injOn (fun i => i+1)
  · intro i hi
    have hh : i < Nat.count Nat.Prime ((N/2+1)+1) := Finset.mem_range.mp hi
    change i+1 ∈ small N
    have hup : Nat.nth Nat.Prime i < (N/2+1)+1 := Nat.nth_lt_of_lt_count hh
    have hlo := Nat.add_two_le_nth_prime i
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    change Nat.nth Nat.Prime ((i+1)-1) - (i+1) ≤ N/2
    rw [Nat.add_sub_cancel]
    omega
  · intro a _ b _ he
    exact Nat.add_right_cancel he

theorem rectangle {N t p : ℕ} (ht : t ∈ small N) (hp : p ∈ core N) :
    p - offset t ∈ Finset.Ioo N (2*N) ∧ t ∈ W (p-offset t) := by
  simp only [small, Finset.mem_filter, Finset.mem_Ico] at ht
  simp only [core, Finset.mem_filter, Finset.mem_Ioc] at hp
  have hpos := offset_pos ht.1.1
  have he : p-offset t + offset t = p := by omega
  simp only [Finset.mem_Ioo, W, D, G, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, he]
  exact ⟨⟨by omega,by omega⟩, ⟨⟨by omega,by omega⟩, by omega⟩, ⟨by omega,by omega⟩,hp.2⟩

/-- A rectangle of (index,good-prime) pairs injects into the indexed witnesses. -/
theorem incidence_bound (N : ℕ) :
    (small N).card * (core N).card ≤ ∑ n ∈ Finset.Ioo N (2*N), (W n).card := by
  rw [← Finset.card_product, ← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn
    (fun a : ℕ × ℕ => (⟨a.2-offset a.1,a.1⟩ : Sigma (fun _ : ℕ => ℕ)))
  · rintro ⟨t,p⟩ h
    obtain ⟨ht,hp⟩ := Finset.mem_product.mp h
    exact Finset.mem_sigma.mpr (rectangle ht hp)
  · rintro ⟨t,p⟩ h₁ ⟨u,q⟩ h₂ he
    obtain ⟨ht,hp⟩ := Finset.mem_product.mp h₁
    obtain ⟨hu,hq⟩ := Finset.mem_product.mp h₂
    have eqt : t = u := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) he
    subst u
    have eqp : p-offset t = q-offset t := congrArg Sigma.fst he
    simp only [small, core, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at ht hp hq
    have : p = q := by omega
    simp [this]

theorem primeCounting_incidence (N : ℕ) :
    Nat.primeCounting (N/2+1) * (core N).card ≤ ∑ n ∈ Finset.Ioo N (2*N), (W n).card :=
  (Nat.mul_le_mul_right _ (count_small N)).trans (incidence_bound N)

end

end PrimeShiftAggregate
