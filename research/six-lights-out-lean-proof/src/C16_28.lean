import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_28 : Infeasible signs 6 parity (traceBox 6 0x1a7ad761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232071238127122221112107320371222027332781377277 0xbcb9995cacaaa9ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x18235304bb40253
    #[
  0x1e1741e16ad9268d92560510,
  0x7421992445158a0708,
  0x4e05aa34909960708,
  0x1d2645d2653155591554a0510
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
