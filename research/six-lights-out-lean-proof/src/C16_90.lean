import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_90 : Infeasible signs 6 parity (traceBox 8 0x6cab199f2b95eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102822232031232127122221172707320731222027332701377277 0xbcb999bcaca6a9ac9ba9abab5aaa6bbbabc99ac99baaaca999abcb9b9a9b 0x18229504b44023f
    #[
  0x4280408042805860808,
  0x4380446083409240808,
  0x438051c043804320808,
  0x61004140160304044181408844c00820b64700874020d38211050283154ac361b
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
