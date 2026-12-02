import PackedKernel

namespace LightsOutBridge

open OMA.S_oeis_a353071

/-- Complete a packed row-space certificate from its first row. The recovered
table is checked independently against all finite-grid equations. -/
def chaseMasks {n : ℕ} (target : Cell n → ℕ) (seed : Array ℕ) : Array (Array ℕ) :=
  (List.range (n-1)).foldl (fun rows r =>
    let current := rows[r]!
    let prev : Array ℕ := if r = 0 then #[] else rows[r-1]!
    let next := Array.ofFn fun j : Fin n =>
      let above := prev.getD j.val 0
      let west := if j.val = 0 then 0 else current[j.val-1]!
      let east := current.getD (j.val+1) 0
      let goal := if hr : r < n then target (⟨r,hr⟩,j) else 0
      goal ^^^ above ^^^ current[j.val]! ^^^ west ^^^ east
    rows.push next) #[seed]

end LightsOutBridge
