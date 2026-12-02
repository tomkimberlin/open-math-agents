import EvaluationCenters
import CenterTopology
import CongruencePoints
import Functional
import ExtraPrime
import MultiSupport
import BendPrime
import BendTopology

/-! Axiom audit of the public declarations in this comparison. -/

#print axioms OMA.TropicalCenters.center
#print axioms OMA.TropicalCenters.center_natural
#print axioms OMA.TropicalCenters.surjective_point
#print axioms OMA.TropicalCenters.center_le_iff
#print axioms OMA.TropicalCenters.center_eq_iff
#print axioms OMA.TropicalCenters.center_ideal_eq_span
#print axioms OMA.TropicalCenters.specializes_iff
#print axioms OMA.TropicalCenters.facePoint
#print axioms OMA.TropicalCenters.facePoint_eq_zero
#print axioms OMA.TropicalCenters.centerRangeOrderIso
#print axioms OMA.TropicalCenters.finite_affine_centers
#print axioms OMA.TropicalCenters.evaluation_injective
#print axioms OMA.TropicalCenters.affineEvaluationPoints
#print axioms OMA.TropicalCenters.continuous_centers_iff
#print axioms OMA.TropicalCenters.continuous_from_tropical_affine_space
#print axioms OMA.TropicalCenters.generic_center_ideal
#print axioms OMA.TropicalCenters.constant_on_spectrum
#print axioms OMA.TropicalCenters.no_affine_homeomorphism
#print axioms OMA.TropicalCenters.valueCongruence
#print axioms OMA.TropicalCenters.valueCongruence_injective
#print axioms OMA.TropicalCenters.maximal_among_scalar_faithful
#print axioms MO72613.Functional.finitePoint
#print axioms MO72613.Functional.finitePoint_max
#print axioms MO72613.Functional.finitePoint_add
#print axioms MO72613.Functional.sparse
#print axioms MO72613.Functional.filled
#print axioms MO72613.Functional.denominator
#print axioms MO72613.Functional.distinct_formal
#print axioms MO72613.Functional.identical_values
#print axioms MO72613.Functional.equal_after_multiplication
#print axioms MO72613.Functional.same_in_localization
#print axioms MO72613.Functional.same_away
#print axioms MO72613.Functional.denominator_nowhere_zero
#print axioms MO72613.Functional.eval_monotone
#print axioms MO72613.Functional.denominator_no_polynomial_inverse
#print axioms MO72613.Functional.denominator_nonunit
#print axioms MO72613.Functional.exists_maximal_off_evaluations
#print axioms MO72613.ExtraPrime.support_add_eq
#print axioms MO72613.ExtraPrime.support_mul_eq
#print axioms MO72613.ExtraPrime.nonMonomial
#print axioms MO72613.ExtraPrime.mem_nonMonomial
#print axioms MO72613.ExtraPrime.mem_nonMonomial_iff
#print axioms MO72613.ExtraPrime.nonMonomial_isPrime
#print axioms MO72613.ExtraPrime.spectralPoint
#print axioms MO72613.ExtraPrime.one_add_X_mem
#print axioms MO72613.ExtraPrime.evaluationPoint
#print axioms MO72613.ExtraPrime.evaluationPoint_mem_basicOpen
#print axioms MO72613.ExtraPrime.spectralPoint_not_mem_basicOpen
#print axioms MO72613.ExtraPrime.evaluation_range_in_proper_open
#print axioms MO72613.ExtraPrime.spectralPoint_not_evaluation
#print axioms MO72613.ExtraPrime.positiveDegree
#print axioms MO72613.ExtraPrime.not_mem_positiveDegree_iff
#print axioms MO72613.ExtraPrime.isUnit_of_ne_zero
#print axioms MO72613.ExtraPrime.le_positiveDegree_of_ne_top
#print axioms MO72613.ExtraPrime.positiveDegree_isMaximal
#print axioms MO72613.ExtraPrime.unique_maximal
#print axioms MO72613.ExtraPrime.X_not_mem_nonMonomial
#print axioms MO72613.ExtraPrime.X_mem_positiveDegree
#print axioms MO72613.ExtraPrime.X_mem_evaluation_zero
#print axioms MO72613.ExtraPrime.nonMonomial_lt_positiveDegree
#print axioms MO72613.ExtraPrime.evaluation_zero_lt_positiveDegree
#print axioms MO72613.ExtraPrime.diamond
#print axioms MO72613.ExtraPrime.positiveDegree_le_of_contains
#print axioms MO72613.ExtraPrime.primes_above_nonMonomial
#print axioms MO72613.ExtraPrime.closedPoint
#print axioms MO72613.ExtraPrime.closure_spectralPoint
#print axioms MO72613.ExtraPrime.map_one_add_X_ne_zero
#print axioms MO72613.ExtraPrime.nonMonomial_ne_kernel
#print axioms OMA.TropicalCenters.MultiSupport.support_add_eq
#print axioms OMA.TropicalCenters.MultiSupport.support_mul_eq
#print axioms OMA.TropicalCenters.MultiSupport.nonMonomial
#print axioms OMA.TropicalCenters.MultiSupport.mem_nonMonomial
#print axioms OMA.TropicalCenters.MultiSupport.nonMonomial_isPrime
#print axioms OMA.TropicalCenters.MultiSupport.supportPoint
#print axioms OMA.TropicalCenters.MultiSupport.faceIdeal
#print axioms OMA.TropicalCenters.MultiSupport.faceIdeal_isPrime
#print axioms OMA.TropicalCenters.MultiSupport.X_mem_faceIdeal
#print axioms OMA.TropicalCenters.MultiSupport.prime_eq_faceIdeal
#print axioms OMA.TropicalCenters.MultiSupport.facePrime
#print axioms OMA.TropicalCenters.MultiSupport.closedSupportOrderIso
#print axioms OMA.TropicalCenters.MultiSupport.basicOpen_separates
#print axioms OMA.TropicalCenters.MultiSupport.finite_closed_support
#print axioms MO72613.Bend.weight
#print axioms MO72613.Bend.Optimal
#print axioms MO72613.Bend.Bends
#print axioms MO72613.Bend.eval_le
#print axioms MO72613.Bend.optimal_mem_support
#print axioms MO72613.Bend.optimal_mul_iff
#print axioms MO72613.Bend.bendIdeal
#print axioms MO72613.Bend.mem_bendIdeal
#print axioms MO72613.Bend.prime_bendIdeal
#print axioms MO72613.Bend.mem_iff_two_maximizers
#print axioms MO72613.Bend.linear_mem_iff
#print axioms MO72613.Bend.finitePoint
#print axioms MO72613.Bend.finiteBendPrime
#print axioms MO72613.Bend.finiteBendPrime_injective
#print axioms MO72613.Bend.finite_bend_locus
#print axioms MO72613.Bend.closed_bend_iff
#print axioms MO72613.Bend.bendTopology_eq_cofinite
#print axioms MO72613.Bend.bendTopology_ne_usual
#print axioms MO72613.Bend.continuous_finiteBendPrime
#print axioms MO72613.Bend.not_embedding_finiteBendPrime
