import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_43 : Infeasible signs 6 parity (traceBox 8 0x47ca9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122221112107320337222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaaa4bbbabc99ac59baaac6999abcb9b9a9b 0x404d8402a7
    #[
  0x4b8d6a16b89260708,
  0x1434ec292c2c992d6cc02d25a6c1edd1a4484f642925674183518,
  0x206010021060070098300420840982010220c090250420c0228120e2080058120481980904400604409842a44720
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
