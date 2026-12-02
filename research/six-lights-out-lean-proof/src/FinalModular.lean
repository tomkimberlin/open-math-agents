import OMAReductions.R_oeis_a353071_R1
import Side5
import Side11
import Final4
import Final9
import Final16
import Final29
import Grid4
import Grid9
import Grid16
import Grid29
import Cert4
import All16
import All29
import Transfer9

open LightsOutBridge in
theorem OMA.solution : OMA.R_oeis_a353071_R1.H3 := by
  refine ⟨Side5.worstCost_eq, ?_, Side11.worstCost_eq, ?_, ?_, ?_⟩
  · exact le_antisymm (Walsh.Grid4.upper_of_infeasible LightsOutBounds.N4.infeasible) Lower4.lower
  · exact le_antisymm (Walsh.Grid9.upper_of_infeasible
      (LightsOutBounds.N9.infeasible_of_29 LightsOutBounds.N29.infeasible)) Lower9.lower
  · exact le_antisymm (Walsh.Grid16.upper_of_infeasible LightsOutBounds.N16.infeasible) Lower16.lower
  · exact le_antisymm (Walsh.Grid29.upper_of_infeasible LightsOutBounds.N29.infeasible) Lower29.lower

#check @OMA.solution
#print axioms OMA.solution
