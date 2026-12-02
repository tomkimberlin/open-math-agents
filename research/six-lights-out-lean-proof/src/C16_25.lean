import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_25 : Infeasible signs 6 parity (traceBox 7 0xaf1a72d761ea9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101333102022232071232127122221112107320371222027332781377277 0xbcb9995cacaaa9ac9ba96babbaaaa5bbabc99ac59baaaca999abcb9b9a9b 0x1002b904015cad5
    #[
  0x34a85b804c89a40708,
  0xfaafe0f8afbe0608,
  0xf92fd8fb2faa0608
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
