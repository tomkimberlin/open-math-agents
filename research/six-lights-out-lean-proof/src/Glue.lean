import CertHelpers
namespace LightsOutBounds
theorem transportCertifiedBox {r k : ℕ} {a : Signs r k} {h : ℤ} {p : Fin k → ℤ}
    {src dest : Box k} (hf : Infeasible a h p src) (equal : ∀ j, src j = dest j) :
    Infeasible a h p dest := by
  simpa only [← funext equal] using hf
end LightsOutBounds
