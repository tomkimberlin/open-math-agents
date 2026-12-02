import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_37 : Infeasible signs 6 parity (traceBox 8 0x4cc93d45ad45eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232031236127122221112107320331222027332701777277 0xbcb999bc4caaa9ac95a9ababbaaaabbbabc99ac59baaac6999abcb9b9a9b 0x4040168b13
    #[
  0x1a2e0232122e0b2a0808,
  0x18062990a298242a04f010202c8e649ac2089860282a61020388cee28f029624619,
  0x6821c420020030540443450e20e0500180a01c1616
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
