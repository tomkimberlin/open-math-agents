import CyclicEnergy
import OMAReductions.R_OeisA234694_conjecture_1_R2

/-! The actual R2.H3 singles out translation zero. -/

namespace PrimeShiftEnergy

open PrimeShiftAggregate

/-- The official conjecture asks that the distinguished translation zero avoid
the exceptional set at every admissible index. -/
theorem official_iff :
    OMA.R_OeisA234694_conjecture_1_R2.H3 ↔
    ∀ (n : ℕ) (_ : 60 < n) [NeZero (4*n)],
      0 ∉ badPhases (scores n) (4*n) ((D n).card*(G n).card) := by
  constructor
  · intro h n hn _
    exact fun hb => (prescribed_fails_iff n).mp hb (h n hn)
  · intro h n hn
    have : NeZero (4*n) := ⟨by omega⟩
    by_contra hbad
    exact h n hn ((prescribed_fails_iff n).mpr hbad)

end PrimeShiftEnergy
