import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_86 : Infeasible signs 6 parity (traceBox 8 0x51496568ab85eed815aaa9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102022232631272127122221112707320731222027332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabb5abc99ac99baaaca999abcb5b9a9b 0x0
    #[
  0x28280a02c58824081280a82a5ac2819924081e46a82a0c9607b8260982a591a028b68799a461d
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
