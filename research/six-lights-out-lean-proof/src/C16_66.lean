import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_66 : Infeasible signs 6 parity (traceBox 9 0x3675eca2d0fab957ac695a2a9 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333108022232031232127122227172107320731226027332701777277 0x5cb999bcacaaa9ac9ba9ababbaaaabbba5c99ac99baaac6999abcb9b9a9b 0x182321040189b33
    #[
  0x1a48d2443d069a24b0cf6160c,
  0x6020a4080410d0c200a1b4e40d11ccca200481240c04049400c1e10154e40d914cca63524,
  0x7d87e87d87d80608,
  0x3c50fa43c70f900708
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
