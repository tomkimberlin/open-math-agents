import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_51 : Infeasible signs 6 parity (traceBox 7 0x9896e2976c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320331222087732701377277 0xbcb999bcac46a5ac9ba9ababbaaaabbbabc99ac59baaaca999abcb9b9a9b 0x0
    #[
  0x448148040810c05a013c04201ba0710
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
