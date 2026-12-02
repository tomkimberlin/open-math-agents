import CertHelpers
namespace LightsOutBounds.N16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem part_10 : Infeasible signs 6 parity (traceBox 10 0x15e35e5a8bb54b2b961ca9d752a8 bounds) :=
  verifyChunk neg packedRows rows_correct 6 parity _ 0x101337102022232031232127122221172107320371222027332701377277 0xbcb9995cacaa69ac95a9ababbaaaa5bbabc99ac59baaaca959ab6b9b9a9b 0x0
    #[
  0x222211024081021bec32200be05113e30862ce5b10ae082c40b5098008811103b2c025c5380a8e2538c22013f000f11a910a8888122250381aa800e60f31315b84108812bdf16aea526
]
    (by decide +kernel) (by decide +kernel)
end LightsOutBounds.N16
