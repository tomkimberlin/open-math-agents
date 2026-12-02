import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_92 : Infeasible signs 6 parity (traceBox 10 0x14628b634b1d9f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031232127722221172707320731222027332701777277 0xbcb999bcaca6a9ac9ba9ababbaaa6bbbabc99ac99baaac6999abc59b9a9b 0x0
    #[
  0x8160418041609940808
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
