import Characters
namespace LightsOutBridge.Walsh.H256
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem means : ∀ j, ∑ s : Fin 256, maskSign (mask j) s.val = mean j := by decide
end LightsOutBridge.Walsh.H256
