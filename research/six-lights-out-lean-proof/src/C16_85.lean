import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_85 : Infeasible signs 6 parity (traceBox 7 0x96168ab85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232031272127122221112707320731222027332701377277 0xbcb999bcaca6a9a49ba9ababbaaaabb5abc99ac99baaaca999abcb9b9a9b 0x0
    #[
  0xcc8bae0ca8ba60708
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
