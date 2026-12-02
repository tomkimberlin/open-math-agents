import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_16 : Infeasible signs 6 parity (traceBox 11 0x94931af75a8d794bab961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x701333102062232031232127122221172107320371222027732701377277 0xbcb9995cacaa69ac9549ababbaaaabbbabc99ac59baaaca999ab6b9b9a9b 0x0
    #[
  0x2a40e24a50aa22b5003809fd0f8ac88ee212e060d18e006a01fc0bf826c8140034b5452c421b3188c2a11c611b206c27182a566202e0c3811528540a3405421c6e9525
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
