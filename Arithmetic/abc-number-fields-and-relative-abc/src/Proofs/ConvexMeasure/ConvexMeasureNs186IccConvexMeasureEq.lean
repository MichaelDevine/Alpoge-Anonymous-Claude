module

public import Proofs.ConvexMeasure.ConvexMeasureNs186PolynomialRingsIff
public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem convex_measure_eq_lem_3162 (T : Icc b a) (U : L) : val (T ⊓ zmodMatrixDef b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have h₁ : T.1 ⊓ (U ⊓ a ⊔ b) = b ⊔ T.1 ⊓ U := by
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ T.2.1, inf_assoc, inf_eq_right.2 T.2.2, inf_comm]
  have h₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 b (T.1 ⊓ U)
  rw [← inf_assoc, inf_eq_left.2 T.2.1] at h₂
  change val (T.1 ⊓ (U ⊓ a ⊔ b)) - val b = _
  rw [h₁]
  linarith

theorem convex_measure_eq_lem_4004 (T : Icc b a) (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator T) (tensor_liouville_le_lem_2 b a x) = tensorLiouvilleDef_126 (propIndicator T.1) x - tensorLiouvilleDef_126 (propIndicator b) x := by
  simp only [integral_le_lem_134]
  rw [← integral_sub (integrable_le_lem_4 _ x) (integrable_le_lem_4 _ x)]
  refine integral_congr_ae (.of_forall fun c => ?_)
  have h := convex_measure_eq_lem_3162 T (x.step c)
  have h' := CoreArithmeticExtendNs4.convex_measure_eq_lem_496 T
  dsimp only
  rw [show (tensor_liouville_le_lem_2 b a x).step c = zmodMatrixDef b a (x.step c) from rfl]
  split_ifs <;> linarith

theorem integral_le_lem_54 (x : FilteredRingGrading L) : (tensor_liouville_le_lem_2 b a x).integrable_integral_eq_of_tendsto_lem = tensorLiouvilleDef_126 (propIndicator a) x - tensorLiouvilleDef_126 (propIndicator b) x := by
  rw [← convex_measure_eq_lem_2104, convex_measure_eq_lem_4004]
  rfl

variable {x x' : FilteredRingGrading L}

end Icc

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
