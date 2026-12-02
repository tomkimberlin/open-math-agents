import CyclicEnergy
import QuickPrime

namespace PrimeShiftEnergy.Example

open PrimeShiftAggregate

def lookupD (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun t => f (t-1)-t ≤ 4*n

def lookupG (f : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (5*n)).filter fun p => quickPrime p = true ∧ quickPrime (f (p-1)-p+1) = true

def lookupScore (f : ℕ → ℕ) (n s : ℕ) : ℕ :=
  ((lookupD f n).filter fun t => n+1+(s+(f (t-1)-t-1))%(4*n) ∈ lookupG f n).card

theorem lookup_correct {f : ℕ → ℕ} {n : ℕ} [NeZero (4*n)]
    (hf : ∀ k < 5*n, Nat.nth Nat.Prime k = f k) :
    D n = lookupD f n ∧ G n = lookupG f n ∧ ∀ s : ℕ, scores n s = lookupScore f n s := by
  have hd : D n = lookupD f n := by
    ext t
    simp only [D,lookupD,Finset.mem_filter]
    apply and_congr_right
    intro ht
    obtain ⟨_,h⟩ := Finset.mem_Ico.mp ht
    rw [offset,hf _ (by omega)]
  have hg : G n = lookupG f n := by
    ext p
    simp only [G,lookupG,Good,Finset.mem_filter,quickPrime_iff]
    apply and_congr_right
    intro hp
    obtain ⟨_,h⟩ := Finset.mem_Ioc.mp hp
    rw [hf _ (by omega)]
  refine ⟨hd,hg,fun s => ?_⟩
  unfold lookupScore
  rw [score_as_naturals,← hg,← hd]
  congr 1
  ext t
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro ht
  have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2
  rw [offset,hf _ (by omega)]

end PrimeShiftEnergy.Example
