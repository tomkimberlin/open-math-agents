import PrimeLookup
import Table226

/-! Exact successes and failures at distinct phases for the tight case n=226. -/

namespace PrimeShiftEnergy.Example226

open PrimeShiftAggregate
open PrimeShiftEnergy.Example (lookup_correct)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- At n=226 the prescribed translation passes H3, while
translation 251 has no hits. These are the actual prime/offset cardinalities. -/
theorem counts226 :
    (D 226).card  = 180 ∧ (G 226).card = 36 ∧ (W 226).card = 2 ∧
    scores 226 (251 : ℕ) = 0 := by
  obtain ⟨hd,hg,hs⟩ := lookup_correct (n := 226) table_correct
  rw [← score_zero,show (0 : ZMod (4*226)) = ((0 : ℕ) : ZMod (4*226)) by rfl,
    hd,hg,hs,hs]
  decide +kernel

theorem one_phase_fails :
    0 ∉ badPhases (scores 226) (4*226) ((D 226).card*(G 226).card) ∧
    ((251 : ℕ) : ZMod (4*226)) ∈ badPhases (scores 226) (4*226) ((D 226).card*(G 226).card) := by
  obtain ⟨hd,hg,hw,hs⟩ := counts226
  simp only [badPhases,Finset.mem_filter,Finset.mem_univ,true_and,score_zero,hd,hg,hw,hs]
  decide

end PrimeShiftEnergy.Example226
