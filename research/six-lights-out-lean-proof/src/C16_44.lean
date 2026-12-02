import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_44 : Infeasible signs 6 parity (traceBox 9 0x24047ea9546ad55eec6975aa8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333702022232037232127122261112107320337222027332707377277 0xbcb999bcacaaa9ac9ba9ababbaa4abbbabc99ac59baaac6999abcb9b9a9b 0x18232b04a9c0263
    #[
  0x14c884a034702c2ca0504888c040a094ecdce0c4e14dcca030b548c9e400a26105a6e063523,
  0x29a060421b8c9302318a1c60b6390e4c64711a9c64701aacc6e73883c1c073191062033389c0e4522,
  0x14201cc46e25a21c4900f069cc8e0ec1800362515,
  0x160616520616074a0808
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
