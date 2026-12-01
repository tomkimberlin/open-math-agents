import OMAReductions.R_wpc_graph_isomorphism_in_p_R1
namespace GraphIsoAudit
open OMA.R_wpc_graph_isomorphism_in_p_R1 OMA.S_wpc_graph_isomorphism_in_p
theorem h2_iff_unrestricted_given_h1 (h : H1) :
    H2 ↔ Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool isIsomorphic) := by
  refine ⟨OMA.R_wpc_graph_isomorphism_in_p_R1.main h, ?_⟩
  intro machine
  exact ⟨isIsomorphic, machine, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
end GraphIsoAudit
#print axioms GraphIsoAudit.h2_iff_unrestricted_given_h1
