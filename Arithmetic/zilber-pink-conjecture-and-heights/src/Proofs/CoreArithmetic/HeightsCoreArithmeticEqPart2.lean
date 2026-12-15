module
public import Proofs.ConvexMeasure.ConvexMeasureNs2122CoreArithmeticNe
public import Proofs.ConvexMeasure.HeightsSumMemDisjointPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
export _root_.PlacedTensorLiouville.Heights (det_eq_lem_342)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CoreArithmeticNs1348
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem core_arithmetic_eq_lem_20440 (x y z : M.F) : det_eq_lem_342 p x y z = primeDef_4 p (MatrixLinearNs1366 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (MatrixLinearNs1366 K) =
      {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    ext v
    simp [MatrixLinearNs1366, Fin.exists_fin_succ, eq_comm]
  unfold det_eq_lem_342 primeDef_4
  convert (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_).symm using 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
  have e := fun i => inj_lt_lem_28.extend_apply (f := MatrixLinearNs1366 K) ![x, y, z] (0 : OnePoint K → M.F) i
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
  · simpa [MatrixLinearNs1366] using e 0
  · simpa [MatrixLinearNs1366] using e 1
  · simpa [MatrixLinearNs1366] using e 2

theorem core_arithmetic_eq_lem_21870 (hM : M.mass_2 = 1) (x y z : M.F) (s : OnePoint K) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p (MatrixLinearNs1366 K) ![x, y, z] s) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) := by
  rw [core_arithmetic_eq_lem_20440]
  exact convex_measure_eq_of_inj_lem_16 hM p inj_lt_lem_28 _ s _

theorem core_arithmetic_eq_zero_lem_752 (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (x y z : W.M.F) : g • det_eq_lem_342 p x y z = det_eq_lem_342 p (g • x) (g • y) (g • z) := by
  rw [core_arithmetic_eq_lem_20440, core_arithmetic_eq_lem_20440, convex_measure_eq_of_inj_lem_32 p W g inj_lt_lem_28]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem core_arithmetic_eq_zero_lem_952 : det_eq_lem_342 p (0 : M.F) 0 0 = 0 := by
  unfold det_eq_lem_342
  simp only [ite_self]
  exact sum_eq_zero_lem_204 p _ _

theorem core_arithmetic_eq_lem_2724 {n n' x y z : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) (hy : FilteredRingGrading.WittSubspacePointsNs4 n n' y)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' z) (a b c : ℝ≥0) :
    det_eq_lem_342 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = det_eq_lem_342 p x y z ⊞₂ (a + b + c) • n := by
  classical
  unfold det_eq_lem_342
  let w : OnePoint K → ℝ≥0 := fun v =>
    if v = ((0 : K) : OnePoint K) then a else if v = ((1 : K) : OnePoint K) then b else c
  have IsConvexMeasureExistsPred58 := sum_mem_lem_820 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = ((0 : K) : OnePoint K) then x else if v = ((1 : K) : OnePoint K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) w
  have sum :
      ∑ v ∈ {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}, w v = a + b + c := by
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp [w, add_assoc]
  rw [sum] at IsConvexMeasureExistsPred58
  rw [← IsConvexMeasureExistsPred58]
  congr 1
  funext v
  simp only [w]
  split_ifs <;> rfl

omit [Infinite K] in
private theorem matrix_linear_le_lem_2138 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') : FilteredRingGrading.WittSubspacePointsNs4 n n' 0 := h.convex_measure_iff_lem_44.2 (convex_measure_eq_zero_lem_1000 n n')

theorem core_arithmetic_eq_lem_7548 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : FilteredRingGrading.ConvexMeasureShiftNs x₁ y₁) (o₂ : FilteredRingGrading.ConvexMeasureShiftNs x₂ y₂) (artinGaloisDef_346 : FilteredRingGrading.ConvexMeasureShiftNs x₃ y₃)
    (h_step_hyp_11262 : FilteredRingGrading.WittSubspacePointsNs4 x₂ y₂ x₁) (h_step_hyp_50742 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₁) (h_step_hyp_51994 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₂) :
    det_eq_lem_342 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have k₃ : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ (x₁ ⊞₂ x₂) :=
    artinGaloisDef_346.convex_measure_iff_lem_44.2 (ConvexMeasureNs1122.box artinGaloisDef_346 (artinGaloisDef_346.convex_measure_iff_lem_44.1 h_step_hyp_50742) (artinGaloisDef_346.convex_measure_iff_lem_44.1 h_step_hyp_51994))
  have s₃ := core_arithmetic_eq_lem_2724 p artinGaloisDef_346 h_step_hyp_50742 h_step_hyp_51994 k₃ 1 1 0
  have s₂ := core_arithmetic_eq_lem_2724 p o₂ h_step_hyp_11262 (matrix_linear_le_lem_2138 o₂) h_step_hyp_11262 0 1 1
  have s₁ := core_arithmetic_eq_lem_2724 p o₁ (matrix_linear_le_lem_2138 o₁) (matrix_linear_le_lem_2138 o₁) (matrix_linear_le_lem_2138 o₁) 1 0 1
  simp only [one_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, core_arithmetic_eq_zero_lem_952, add_zero, zero_add] at s₁ s₂ s₃
  rw [s₃, s₂, s₁, one_add_one_eq_two]

theorem core_arithmetic_eq_lem_17900 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : FilteredRingGrading.ConvexMeasureShiftNs x₁ y₁) (o₂ : FilteredRingGrading.ConvexMeasureShiftNs x₂ y₂) (artinGaloisDef_346 : FilteredRingGrading.ConvexMeasureShiftNs x₃ y₃)
    (h_step_hyp_11262 : FilteredRingGrading.WittSubspacePointsNs4 x₂ y₂ x₁) (h_step_hyp_50742 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₁) (h_step_hyp_51994 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₂)
    (i₁₂ : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₁ x₂ = 0) (h_step_hyp_3908 : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₃ x₁ = 0) (h_step_hyp_40458 : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₃ x₂ = 0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₁ ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₂ ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₃ ^ 2) := by
  rw [core_arithmetic_eq_lem_7548 p o₁ o₂ artinGaloisDef_346 h_step_hyp_11262 h_step_hyp_50742 h_step_hyp_51994]
  have e : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₃ ((2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂) = 0 := by
    rw [ConvexMeasureNs1122.convex_measure_eq_lem_5946 artinGaloisDef_346 ((artinGaloisDef_346.convex_measure_iff_lem_44.1 h_step_hyp_50742).smul 2) ((artinGaloisDef_346.convex_measure_iff_lem_44.1 h_step_hyp_51994).smul 2),
      convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, h_step_hyp_3908, h_step_hyp_40458]
    simp
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ ((2 : ℝ≥0) • x₃), convex_measure_eq_lem_1146 2 x₃, e, convex_measure_le_lem_1476, i₁₂,
    convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884]
  push_cast
  ring

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.Heights.CoreArithmeticNs1348
