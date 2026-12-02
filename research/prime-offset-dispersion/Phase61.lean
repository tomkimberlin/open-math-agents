import PrimeLookup
import Table61

/-! Exact successes and failures at distinct phases for the first permissible n. -/

namespace PrimeShiftEnergy.Example

open PrimeShiftAggregate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- At the first allowed index the prescribed translation passes H3, while
translation 43 has no hits. These are the actual prime/offset cardinalities. -/
theorem counts61 :
    (D 61).card = 60 ∧ (G 61).card = 17 ∧ (W 61).card = 6 ∧
    scores 61 (43 : ℕ) = 0 := by
  obtain ⟨hd,hg,hs⟩ := lookup_correct (n := 61) table_correct
  rw [← score_zero,show (0 : ZMod (4*61)) = ((0 : ℕ) : ZMod (4*61)) by rfl,
    hd,hg,hs,hs]
  decide +kernel

theorem one_phase_fails :
    0 ∉ badPhases (scores 61) (4*61) ((D 61).card*(G 61).card) ∧
    ((43 : ℕ) : ZMod (4*61)) ∈ badPhases (scores 61) (4*61) ((D 61).card*(G 61).card) := by
  obtain ⟨hd,hg,hw,hs⟩ := counts61
  simp only [badPhases,Finset.mem_filter,Finset.mem_univ,true_and,score_zero,hd,hg,hw,hs]
  decide

end PrimeShiftEnergy.Example
