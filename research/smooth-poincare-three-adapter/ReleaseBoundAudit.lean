import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.ReverseZerothOrderBound

/-! Check the release's norm-comparison corollary and the pinned Mathlib signature
used in the proof. This audit only imports the analytic dependency. -/

#check @MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal
#check @DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm_zero_toReal_le_norm
#print axioms DifferentialGeometry.Analysis.Sobolev.Tensor.tensorPouSobolevHsNorm_zero_toReal_le_norm
