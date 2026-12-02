import PackedLower

namespace LightsOutBridge
open OMA.S_oeis_a353071

/-- Minimum press count for the solvable board produced by `a`, as it appears
inside the supremum defining the project's `worstCost`. -/
noncomputable def witnessCost {n : ℕ} (a : Board n) : ℕ :=
  sInf {k : ℕ | ∃ b : Board n, (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = k}

theorem witnessCost_eq_of_all_translates {n k : ℕ} (a : Board n) (ha : weight a = k)
    (hq : ∀ q : Board n, Quiet q → k ≤ weight (a + q)) : witnessCost a = k := by
  have hmem : k ∈ {v : ℕ | ∃ b : Board n,
      (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = v} :=
    ⟨a, rfl, ha⟩
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hmem)
  apply le_csInf ⟨k, hmem⟩
  rintro _ ⟨b, hb, rfl⟩
  simpa only [add_sub_cancel] using hq (b-a) (quiet_iff_same.mpr hb)

theorem witnessCost_eq_of_packed {n d k : ℕ} (masks : Fin d → ℕ) (b : ℕ)
    (complete : ∀ q : Board n, Quiet q → ∃ x, q = combine (generator masks) x)
    (h : allHeavy (n*n) k masks b = true) (hw : packedWeight (n*n) b = k) :
    witnessCost (maskBoard b : Board n) = k := by
  apply witnessCost_eq_of_all_translates _ ((weight_of_mask b).trans hw)
  intro q hq
  obtain ⟨x, rfl⟩ := complete q hq
  exact allHeavy_sound masks b h x

end LightsOutBridge
