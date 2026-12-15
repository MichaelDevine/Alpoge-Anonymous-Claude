module

public import Proofs.ConvexMeasure.ConvexMeasureNs186PolynomialRingsIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem convex_measure_eq_lem_3162 (T : Icc b a) (U : L) :
    val (T ⊓ zmodMatrixDef b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ zmodMatrixDef b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_496, hT]
  linarith

theorem convex_measure_eq_lem_4004 (T : Icc b a) (x : FilteredRingGrading L) :
    tensorLiouvilleDef_126 (propIndicator T) (tensor_liouville_le_lem_2 b a x) = tensorLiouvilleDef_126 (propIndicator T.1) x - tensorLiouvilleDef_126 (propIndicator b) x := by
  rw [integral_le_lem_134, integral_le_lem_134, integral_le_lem_134,
    ← integral_sub (integrable_le_lem_4 _ _) (integrable_le_lem_4 _ _)]
  congr 1
  ext c
  have hs : (tensor_liouville_le_lem_2 b a x).step c = zmodMatrixDef b a (x.step c) := by
    unfold FilteredRingGrading.tensor_liouville_le_lem_2
    exact FilteredRingGrading.convex_measure_eq_lem_2960 _ _ _ _ _ _ _
  rw [hs, convex_measure_eq_lem_3162, CoreArithmeticExtendNs4.convex_measure_eq_lem_496]
  split_ifs <;> ring

theorem integral_le_lem_54 (x : FilteredRingGrading L) : (tensor_liouville_le_lem_2 b a x).integrable_integral_eq_of_tendsto_lem = tensorLiouvilleDef_126 (propIndicator a) x - tensorLiouvilleDef_126 (propIndicator b) x := by
  rw [← convex_measure_eq_lem_2104, convex_measure_eq_lem_4004]
  rfl

variable {x x' : FilteredRingGrading L}

end Icc

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
