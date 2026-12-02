import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_48 : Infeasible signs 6 parity (traceBox 6 0xd22966c0c6d75aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333702022232031232127122221112107320331222087332701377277 0xbcb999bcaca6a9ac9ba9ababbaaaabbbabc99ac593aaaca959abcb9b9a9b 0x0
    #[
  0x21012081a080b8a0808
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
