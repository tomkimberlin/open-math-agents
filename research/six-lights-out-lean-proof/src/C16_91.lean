import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_91 : Infeasible signs 6 parity (traceBox 9 0x28a634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222027332701377277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abcb5b9a9b 0x0
    #[
  0xa16021a02160b920808
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
