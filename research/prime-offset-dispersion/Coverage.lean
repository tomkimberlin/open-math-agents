import Aggregate

namespace PrimeShiftAggregate
noncomputable section

def tail (N : ℕ) : Finset ℕ := (small N).filter (3 ≤ ·)

theorem offset_one : offset 1 = 1 := by simp [offset,Nat.nth_prime_zero_eq_two]
theorem offset_two : offset 2 = 1 := by simp [offset,Nat.nth_prime_one_eq_three]

theorem one_in_small {N : ℕ} (hN : 3 ≤ N) : 1 ∈ small N := by
  simp only [small, Finset.mem_filter, Finset.mem_Ico, offset_one]
  omega

theorem tail_card (N : ℕ) : (small N).card ≤ (tail N).card + 2 := by
  have incl : small N ⊆ tail N ∪ ({1,2} : Finset ℕ) := by
    intro t ht
    by_cases hh : 3 ≤ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht,hh⟩)
    have hp := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
    exact Finset.mem_union_right _ (by simp; omega)
  have h := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  simpa using h

theorem offset_inj {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (he : offset a = offset b) : a = b := by
  have ha' : a-2+2=a := by omega
  have hb' : b-2+2=b := by omega
  have eq : a-2=b-2 := offset_tail_strict.injective (by simpa only [ha',hb'] using he)
  omega

theorem offset_tail_pos {a : ℕ} (ha : 3 ≤ a) : 1 < offset a := by
  have hh := offset_tail_strict (show 0 < a-2 by omega)
  simpa only [Nat.zero_add,Nat.sub_add_cancel (show 2≤a by omega),offset_two] using hh

theorem covered_rect {N t p : ℕ} (ht : t ∈ small N) (hp : p ∈ core N) :
    p-offset t ∈ covered N := by
  obtain ⟨hn,hw⟩ := rectangle ht hp
  exact Finset.mem_filter.mpr ⟨hn,t,hw⟩

/-- Different good primes give the shifts p-1. Offsets from indices starting
at 3, applied to the least good prime, give further, strictly smaller shifts. -/
theorem distinct_shifts {N : ℕ} (hN : 3 ≤ N) (hc : (core N).Nonempty) :
    (core N).card + (tail N).card ≤ (covered N).card := by
  let p₀ := (core N).min' hc
  have h₀ : p₀ ∈ core N := Finset.min'_mem _ _
  have hmin {p : ℕ} (hp : p ∈ core N) : p₀ ≤ p := Finset.min'_le _ _ hp
  let f := fun p : ℕ => p - 1
  let g := fun t : ℕ => p₀ - offset t
  have cf : ((core N).image f).card = (core N).card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb eq
    have h₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
    have h₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
    change a-1=b-1 at eq
    omega
  have cg : ((tail N).image g).card = (tail N).card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb eq
    obtain ⟨hsa,hpa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hsb,hpb⟩ := Finset.mem_filter.mp hb
    have hda := (Finset.mem_filter.mp hsa).2
    have hdb := (Finset.mem_filter.mp hsb).2
    have hprime := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₀).1).1
    change p₀-offset a = p₀-offset b at eq
    apply offset_inj (by omega) (by omega)
    omega
  have dis : Disjoint ((core N).image f) ((tail N).image g) := by
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hz'
    have hm := hmin hp
    have hh := offset_tail_pos (Finset.mem_filter.mp ht).2
    have hpr := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₀).1).1
    change p₀-offset t = p-1 at e
    omega
  have inc : (core N).image f ∪ (tail N).image g ⊆ covered N := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      simpa only [f,offset_one] using covered_rect (one_in_small hN) hp
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact covered_rect (Finset.mem_filter.mp ht).1 h₀
  simpa only [Finset.card_union_of_disjoint dis,cf,cg] using Finset.card_le_card inc

theorem distinct_shifts_primeCounting {N : ℕ} (hN : 3 ≤ N) (hc : (core N).Nonempty) :
    (core N).card + Nat.primeCounting (N/2+1) ≤ (covered N).card + 2 := by
  have h := distinct_shifts hN hc
  have hs := count_small N
  have ht := tail_card N
  omega

theorem exists_many_witnesses {N : ℕ} (hN : 2 ≤ N) :
    ∃ n ∈ Finset.Ioo N (2*N), Nat.primeCounting (N/2+1) * (core N).card ≤ (N-1) * (W n).card := by
  have nonempty : (Finset.Ioo N (2*N)).Nonempty :=
    ⟨N+1,Finset.mem_Ioo.mpr ⟨by omega,by omega⟩⟩
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image _ (fun m => (W m).card) nonempty
  refine ⟨n,hn,(primeCounting_incidence N).trans ?_⟩
  have h := Finset.sum_le_sum hm
  simpa [show 2*N-N-1=N-1 by omega] using h

end
end PrimeShiftAggregate
