import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_15 : Infeasible signs 6 parity (traceBox 10 0x1312f75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127122221172107320371222027732701377277 0xbcb9995cac4a69ac95a9ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x0
    #[
  0x2131106024a022802610dda170c
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
