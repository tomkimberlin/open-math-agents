import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_42 : Infeasible signs 6 parity (traceBox 7 0xa9146ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122221112107320331222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaaaabbbabc99ac595aaac6999abcb9b9a9b 0x80cd9c202696a540263
    #[
  0x7568508667520608,
  0x8120c5208120d4c0808,
  0x10c20825208848214a86a74e0610,
  0xf04ea4f40ec0608,
  0x4f00fc0f04e60608
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
