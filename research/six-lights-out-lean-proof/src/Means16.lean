import Characters
namespace LightsOutBridge.Walsh.H16
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem means : ∀ j, ∑ s : Fin 16, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H16
