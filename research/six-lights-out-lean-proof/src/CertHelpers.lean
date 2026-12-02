import FastRows
import RadixTree

namespace LightsOutBounds

theorem verifyChunk {k : ℕ} [NeZero k] (neg : Fin 256 → ℕ → Bool) (rows : Fin 256 → ℕ)
    (hrows : ∀ s, rows s = encodeCols (2^32) k (fun j => (neg s j).toNat))
    (h : ℤ) (p : Fin k → ℤ) (b : Box k) (low high tree : ℕ) (data : Array ℕ)
    (he : ∀ j, b j = unpackBox k low high j)
    (hc : radixCheck 32 rows h p (fun i => readWeights data[i]!) (readTree k 32 tree).1 low high = true) :
    Infeasible (signOf neg) h p b := by
  rw [funext he]
  exact radixCheck_sound 32 neg rows hrows h p _ _ low high hc

end LightsOutBounds
