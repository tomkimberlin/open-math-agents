import Mathlib

namespace PrimeShiftEnergy

/-- A sorted finite prime table with correct endpoint count certifies the values
of the noncomputable increasing enumeration used in the statement. -/
theorem nth_of_table {B L : ℕ} {tab : Fin B → ℕ}
    (hs : StrictMono tab) (hp : ∀ i, (tab i).Prime ∧ tab i < L)
    (hc : ((Finset.range L).filter Nat.Prime).card = B) (i : Fin B) :
    Nat.nth Nat.Prime i.val = tab i := by
  have hall : Finset.univ.image tab = (Finset.range L).filter Nat.Prime := by
    apply Finset.eq_of_subset_of_card_le
    · intro p h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hp u).2,(hp u).1⟩
    · rw [hc,Finset.card_image_of_injective _ hs.injective,Finset.card_univ,Fintype.card_fin]
  have hpre : (Finset.range (tab i)).filter Nat.Prime = (Finset.Iio i).image tab := by
    ext p
    constructor
    · intro h
      obtain ⟨hl,hp'⟩ := Finset.mem_filter.mp h
      have hl' := Finset.mem_range.mp hl
      have hp'' : p ∈ Finset.univ.image tab := by
        rw [hall]
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hl' (hp i).2),hp'⟩
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp''
      exact Finset.mem_image.mpr ⟨u,Finset.mem_Iio.mpr (hs.lt_iff_lt.mp hl'),rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hs (Finset.mem_Iio.mp hu)),(hp u).1⟩
  have hh : Nat.count Nat.Prime (tab i) = i.val := by
    rw [Nat.count_eq_card_filter_range,hpre,Finset.card_image_of_injective _ hs.injective,Fin.card_Iio]
  rw [← hh, Nat.nth_count (hp i).1]

end PrimeShiftEnergy
