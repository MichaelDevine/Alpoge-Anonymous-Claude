module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L] {n n' m m' x z : FilteredRingGrading L} (h : ConvexMeasureShiftNs n n')
include h

theorem witt_subspace_eq_of_matrix_zmod_lem : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n := (convex_measure_eq_lem_916 h).1
theorem matrix_linear_eq_of_matrix_lem_4 (hz : WittSubspacePointsNs4 n n' z) : ConvexMeasureNs1122 n n' z := h.convex_measure_iff_lem_44.1 hz
theorem matrix_linear_prop_lem_2440 (hz : 0 ≤ tensorLiouvilleDef_126 z n + tensorLiouvilleDef_126 z n') : WittSubspacePointsNs4 n n' z :=
  h.convex_measure_iff_lem_44.2 ((h.convex_measure_iff_lem_230 z).antisymm hz)
theorem core_arithmetic_eq_lem_22350 (hz : WittSubspacePointsNs4 n n' z) : tensorLiouvilleDef_126 z n' = -tensorLiouvilleDef_126 z n :=
  eq_neg_of_add_eq_zero_right (h.matrix_linear_eq_of_matrix_lem_4 hz)
theorem core_arithmetic_eq_lem_10374 (hx : WittSubspacePointsNs4 n n' x) (hz : WittSubspacePointsNs4 n n' z) (t : ℝ≥0) :
    tensorLiouvilleDef_126 z (x ⊞₂ t • n) = tensorLiouvilleDef_126 z x + t * tensorLiouvilleDef_126 z n := by
  rw [(h.smul t).convex_measure_le_lem_3684 (h.convex_measure_eq_lem_2440 hx t) (h.convex_measure_eq_lem_2440 hz t), convex_measure_eq_lem_5064]
theorem box (hm : ConvexMeasureShiftNs m m') (h₁ : WittSubspacePointsNs4 n n' m) (h₂ : WittSubspacePointsNs4 n n' m') : ConvexMeasureShiftNs (m ⊞₂ n) (m' ⊞₂ n') :=
  (convex_measure_eq_zero_lem_826 h hm (h.matrix_linear_eq_of_matrix_lem_4 h₁) (h.matrix_linear_eq_of_matrix_lem_4 h₂)).1
theorem core_arithmetic_prop_lem_1120 (hm : ConvexMeasureShiftNs m m') (h₁ : WittSubspacePointsNs4 n n' m) (h₂ : WittSubspacePointsNs4 n n' m') (hz : WittSubspacePointsNs4 n n' z)
    (hz' : WittSubspacePointsNs4 m m' z) : WittSubspacePointsNs4 (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).convex_measure_iff_lem_44.2 ((convex_measure_eq_zero_lem_826 h hm (h.matrix_linear_eq_of_matrix_lem_4 h₁) (h.matrix_linear_eq_of_matrix_lem_4 h₂)).2 z (h.matrix_linear_eq_of_matrix_lem_4 hz)
    (hm.matrix_linear_eq_of_matrix_lem_4 hz'))
end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureShiftNs
