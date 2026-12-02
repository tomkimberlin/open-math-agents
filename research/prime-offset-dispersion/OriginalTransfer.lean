import Coverage
import OMAReductions.R_OeisA234694_conjecture_1_R2

/-! The parent R2 reduction is by @perturbedmuffin, pull request 128949.
Here every admissible index gives a different witness in the original
sequence. The quantitative consequence of H2 only assumes that hypothesis. -/
namespace PrimeShiftAggregate
noncomputable section

def H3At (n : ℕ) : Prop := (D n).card * (G n).card ≤ 16*n*(W n).card

theorem parent_h3 : OMA.R_OeisA234694_conjecture_1_R2.H3 ↔ ∀ n, 60<n → H3At n := Iff.rfl

theorem witnesses_le_original (n : ℕ) : (W n).card ≤ OeisA234694.a n := by
  let f := fun k : ℕ => Good (k + Nat.nth Nat.Prime (n-k-1))
  have hcard : OeisA234694.a n = ((Finset.Ico 1 n).filter f).card := by
    rw [OeisA234694.a, Finset.card_filter]
  rw [hcard]
  apply Finset.card_le_card_of_injOn (fun t => n-t)
  · intro t ht
    obtain ⟨htD,htG⟩ := Finset.mem_filter.mp ht
    have htI : t ∈ Finset.Ico 1 n := (Finset.mem_filter.mp htD).1
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp htI
    have hg : Good (n + offset t) := (Finset.mem_filter.mp htG).2
    have hprime := Nat.add_two_le_nth_prime (t-1)
    have he : n-t + Nat.nth Nat.Prime (t-1) = n+offset t := by unfold offset; omega
    change n-t ∈ (Finset.Ico 1 n).filter f
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
    change Good (n-t + Nat.nth Nat.Prime (n-(n-t)-1))
    rw [show n-(n-t)-1=t-1 by omega,he]
    exact hg
  · intro t ht u hu he
    have ht' : t < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
    have hu' : u < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
    change n-t=n-u at he
    omega

/-- An average budget gives at least one shift satisfying the literal factor-16
inequality. The budget is a new hypothesis. -/
theorem exists_h3at_of_budget {N : ℕ} (hN : 2 ≤ N)
    (budget : ∑ n ∈ Finset.Ioo N (2*N), (D n).card * (G n).card ≤
      16*N*((small N).card*(core N).card)) :
    ∃ n ∈ Finset.Ioo N (2*N), H3At n := by
  have hw : (Finset.Ioo N (2*N)).Nonempty := ⟨N+1,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩
  by_contra! fail
  have bad (n : ℕ) (hn : n ∈ Finset.Ioo N (2*N)) : 16*n*(W n).card < (D n).card*(G n).card :=
    Nat.lt_of_not_ge (fail n hn)
  have hlt := Finset.sum_lt_sum_of_nonempty hw bad
  have hsum := Nat.mul_le_mul_left (16*N) (incidence_bound N)
  rw [Finset.mul_sum] at hsum
  have hl (n : ℕ) (hn : n ∈ Finset.Ioo N (2*N)) : 16*N*(W n).card ≤ 16*n*(W n).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Finset.mem_Ioo.mp hn).1.le)
  exact (not_lt_of_ge ((budget.trans hsum).trans (Finset.sum_le_sum hl))) hlt

def positiveCount (X Y : ℕ) : ℕ :=
  ((Finset.Ioo X Y).filter fun n => 0 < OeisA234694.a n).card

/-- A single good prime yields distinct positive sequence entries throughout a
specified window. The proof explicitly counts the indices from 2 onward. -/
theorem many_positive_of_good {X L p : ℕ} (hLX : L ≤ X) (hp : p ∈ G (X+L)) :
    Nat.primeCounting (L+1)-1 ≤ positiveCount X (5*(X+L)) := by
  have foo : (Finset.Icc 2 (Nat.primeCounting (L+1))).card = Nat.primeCounting (L+1)-1 := by
    rw [Nat.card_Icc]
    omega
  rw [←foo]
  have prime_mem {t : ℕ} (ht : t ∈ Finset.Icc 2 (Nat.primeCounting (L+1))) :
      2 ≤ t ∧ t ≤ L ∧ 0 < offset t ∧ offset t ≤ L := by
    obtain ⟨ht₂,hπ⟩ := Finset.mem_Icc.mp ht
    change t ≤ Nat.count Nat.Prime (L+1+1) at hπ
    have hi : t-1 < Nat.count Nat.Prime (L+1+1) := by omega
    have hi' : Nat.nth Nat.Prime (t-1) < L+1+1 := Nat.nth_lt_of_lt_count hi
    have h₁ := Nat.add_two_le_nth_prime (t-1)
    unfold offset
    omega
  obtain ⟨hpi,hgood⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hpi
  apply Finset.card_le_card_of_injOn (fun t => p-offset t)
  · intro t ht
    obtain ⟨ht₂,htL,hdp,hdL⟩ := prime_mem ht
    have he : p-offset t+offset t=p := by omega
    have hw : t ∈ W (p-offset t) := by
      simp only [W, D, G, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc, he]
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩, ⟨by omega,by omega⟩,hgood⟩
    change p-offset t ∈ (Finset.Ioo X (5*(X+L))).filter fun n => 0 < OeisA234694.a n
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,
      (Finset.card_pos.mpr ⟨t,hw⟩).trans_le (witnesses_le_original _)⟩
  · intro t ht u hu he
    obtain ⟨ht₂,_,_,hd₁⟩ := prime_mem ht
    obtain ⟨hu₂,_,_,hd₂⟩ := prime_mem hu
    change p-offset t = p-offset u at he
    exact offset_inj ht₂ hu₂ (by omega)

theorem many_positive_of_parent_h2 (h : OMA.R_OeisA234694_conjecture_1_R2.H2)
    {X L : ℕ} (hLX : L ≤ X) (hlarge : 60 < X+L) :
    Nat.primeCounting (L+1)-1 ≤ positiveCount X (5*(X+L)) := by
  obtain ⟨p,hp⟩ := h (X+L) hlarge
  exact many_positive_of_good hLX hp

end
end PrimeShiftAggregate
