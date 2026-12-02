import Glue
import C29_0
import C29_1
import C29_2
import C29_3
import C29_4
import C29_5
import C29_6
import C29_7
import C29_8
import C29_9
import C29_10
import C29_11
import C29_12
import C29_13
import C29_14
import C29_15
import C29_16
import C29_17
import C29_18
import C29_19
import C29_20
import C29_21
import C29_22
import C29_23
import C29_24
import C29_25
import C29_26
import C29_27
import C29_28
namespace LightsOutBounds.N29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem infeasible : Infeasible signs 6 parity bounds :=
  (split_infeasible 27 (-1) (by decide) (split_infeasible 15 (-1) (by decide) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_0 (by decide +kernel)) (split_infeasible 48 (-2) (by decide) (transportCertifiedBox part_1 (by decide +kernel)) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_2 (by decide +kernel)) (split_infeasible 5 (0) (by decide) (transportCertifiedBox part_3 (by decide +kernel)) (transportCertifiedBox part_4 (by decide +kernel)))))) (split_infeasible 45 (-1) (by decide) (split_infeasible 11 (-1) (by decide) (split_infeasible 19 (-1) (by decide) (transportCertifiedBox part_5 (by decide +kernel)) (transportCertifiedBox part_6 (by decide +kernel))) (split_infeasible 43 (-1) (by decide) (transportCertifiedBox part_7 (by decide +kernel)) (transportCertifiedBox part_8 (by decide +kernel)))) (split_infeasible 22 (-1) (by decide) (split_infeasible 24 (-1) (by decide) (transportCertifiedBox part_9 (by decide +kernel)) (transportCertifiedBox part_10 (by decide +kernel))) (split_infeasible 38 (-1) (by decide) (transportCertifiedBox part_11 (by decide +kernel)) (transportCertifiedBox part_12 (by decide +kernel)))))) (split_infeasible 45 (-1) (by decide) (split_infeasible 34 (-1) (by decide) (split_infeasible 30 (-1) (by decide) (transportCertifiedBox part_13 (by decide +kernel)) (split_infeasible 39 (-2) (by decide) (transportCertifiedBox part_14 (by decide +kernel)) (transportCertifiedBox part_15 (by decide +kernel)))) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_16 (by decide +kernel)) (split_infeasible 8 (-1) (by decide) (transportCertifiedBox part_17 (by decide +kernel)) (split_infeasible 11 (-1) (by decide) (split_infeasible 22 (-1) (by decide) (transportCertifiedBox part_18 (by decide +kernel)) (transportCertifiedBox part_19 (by decide +kernel))) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_20 (by decide +kernel)) (transportCertifiedBox part_21 (by decide +kernel))))))) (split_infeasible 34 (-1) (by decide) (split_infeasible 24 (-1) (by decide) (split_infeasible 7 (-1) (by decide) (transportCertifiedBox part_22 (by decide +kernel)) (transportCertifiedBox part_23 (by decide +kernel))) (transportCertifiedBox part_24 (by decide +kernel))) (split_infeasible 5 (0) (by decide) (split_infeasible 32 (0) (by decide) (split_infeasible 20 (-1) (by decide) (transportCertifiedBox part_25 (by decide +kernel)) (transportCertifiedBox part_26 (by decide +kernel))) (transportCertifiedBox part_27 (by decide +kernel))) (transportCertifiedBox part_28 (by decide +kernel))))))

#print axioms infeasible
end LightsOutBounds.N29
