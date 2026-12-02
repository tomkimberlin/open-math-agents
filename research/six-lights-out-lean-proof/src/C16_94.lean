import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_94 : Infeasible signs 6 parity (traceBox 12 0x4c4aed46a8b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221772707320731222027332707777277 0xbcb999bcac46a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb9b9a9b 0x0
    #[
  0x10b07030b03070b4700080f0010500810100d23981714
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
