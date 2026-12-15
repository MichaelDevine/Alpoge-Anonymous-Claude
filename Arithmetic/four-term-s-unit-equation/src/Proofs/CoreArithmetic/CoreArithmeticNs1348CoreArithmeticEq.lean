module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticNe
public import Proofs.ConvexMeasure.HeightsSumMemDisjoint

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1348
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem core_arithmetic_eq_lem_20440 (x y z : M.F) : det_eq_lem_342 p x y z = primeDef_4 p (MatrixLinearNs1366 K) ![x, y, z] OnePoint.infty := by
  classical
  have nodes : Finset.univ.image (MatrixLinearNs1366 K) = {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
    simp [Fin.univ_succ, MatrixLinearNs1366]
  rw [det_eq_lem_342, primeDef_4, nodes]
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (nodes ▸ core_arithmetic_eq_lem_15176)
  rw [inj_lt_lem_28.extend_apply]
  fin_cases i <;> simp [MatrixLinearNs1366]

theorem core_arithmetic_eq_lem_21870 (hM : M.mass_2 = 1) (x y z : M.F) (s : OnePoint K) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (primeDef_4 p (MatrixLinearNs1366 K) ![x, y, z] s) = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p x y z) := by
  rw [core_arithmetic_eq_lem_20440, convex_measure_eq_of_inj_lem_16 hM p inj_lt_lem_28 _ s]

theorem core_arithmetic_eq_zero_lem_752 (W : ConvexMeasureNs210 K) (g : SchemesCurvesNs400) (x y z : W.M.F) : g • det_eq_lem_342 p x y z = det_eq_lem_342 p (g • x) (g • y) (g • z) := by
  rw [core_arithmetic_eq_lem_20440, core_arithmetic_eq_lem_20440, convex_measure_eq_of_inj_lem_32 p W g inj_lt_lem_28]
  congr 1
  funext v
  fin_cases v <;> rfl

theorem core_arithmetic_eq_zero_lem_952 : det_eq_lem_342 p (0 : M.F) 0 0 = 0 := by
  simp only [det_eq_lem_342, ite_self, sum_eq_zero_lem_204]

theorem core_arithmetic_eq_lem_2724 {n n' x y z : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) (hy : FilteredRingGrading.WittSubspacePointsNs4 n n' y)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' z) (a b c : ℝ≥0) :
    det_eq_lem_342 p (x ⊞₂ a • n) (y ⊞₂ b • n) (z ⊞₂ c • n) = det_eq_lem_342 p x y z ⊞₂ (a + b + c) • n := by
  classical
  have one : ((1 : K) : OnePoint K) ≠ (0 : K) := by simp
  have keep := sum_mem_lem_820 p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty hn
    (fun v _ => by split_ifs <;> assumption) fun v => if v = (0 : K) then a else if v = (1 : K) then b else c
  rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)] at keep
  simp only [one, OnePoint.infty_ne_coe, ite_true, ite_false, ← add_assoc] at keep
  rw [det_eq_lem_342, det_eq_lem_342]
  convert keep using 3 with v
  split_ifs <;> rfl

theorem core_arithmetic_eq_lem_7548 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : FilteredRingGrading.ConvexMeasureShiftNs x₁ y₁) (o₂ : FilteredRingGrading.ConvexMeasureShiftNs x₂ y₂) (artinGaloisDef_346 : FilteredRingGrading.ConvexMeasureShiftNs x₃ y₃)
    (h_step_hyp_11262 : FilteredRingGrading.WittSubspacePointsNs4 x₂ y₂ x₁) (h_step_hyp_50742 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₁) (h_step_hyp_51994 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₂) :
    det_eq_lem_342 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂) = (2 : ℝ≥0) • x₁ ⊞₂ (2 : ℝ≥0) • x₂ ⊞₂ (2 : ℝ≥0) • x₃ := by
  have zero : ∀ {n n' : M.F}, FilteredRingGrading.ConvexMeasureShiftNs n n' → FilteredRingGrading.WittSubspacePointsNs4 n n' 0 := fun h => h.convex_measure_iff_lem_44.2 (convex_measure_eq_zero_lem_1000 _ _)
  have e₁ := core_arithmetic_eq_lem_2724 p o₁ (zero o₁) (zero o₁) (zero o₁) 1 0 1
  have e₂ := core_arithmetic_eq_lem_2724 p o₂ h_step_hyp_11262 (zero o₂) h_step_hyp_11262 0 1 1
  have e₃ := core_arithmetic_eq_lem_2724 p artinGaloisDef_346 h_step_hyp_50742 h_step_hyp_51994 (artinGaloisDef_346.convex_measure_eq_lem_6714 h_step_hyp_50742 h_step_hyp_51994) 1 1 0
  simp only [one_smul, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, core_arithmetic_eq_zero_lem_952, add_zero, zero_add, one_add_one_eq_two]
    at e₁ e₂ e₃
  rw [e₃, e₂, e₁]

theorem core_arithmetic_eq_lem_17900 {x₁ x₂ x₃ y₁ y₂ y₃ : M.F} (o₁ : FilteredRingGrading.ConvexMeasureShiftNs x₁ y₁) (o₂ : FilteredRingGrading.ConvexMeasureShiftNs x₂ y₂) (artinGaloisDef_346 : FilteredRingGrading.ConvexMeasureShiftNs x₃ y₃)
    (h_step_hyp_11262 : FilteredRingGrading.WittSubspacePointsNs4 x₂ y₂ x₁) (h_step_hyp_50742 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₁) (h_step_hyp_51994 : FilteredRingGrading.WittSubspacePointsNs4 x₃ y₃ x₂)
    (i₁₂ : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₁ x₂ = 0) (h_step_hyp_3908 : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₃ x₁ = 0) (h_step_hyp_40458 : CoreArithmeticNs3666.tensorLiouvilleDef_126 x₃ x₂ = 0) :
    CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (det_eq_lem_342 p (x₁ ⊞₂ x₃) (x₂ ⊞₂ x₃) (x₁ ⊞₂ x₂)) ^ 2 =
      4 * (CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₁ ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₂ ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem x₃ ^ 2) := by
  rw [core_arithmetic_eq_lem_7548 p o₁ o₂ artinGaloisDef_346 h_step_hyp_11262 h_step_hyp_50742 h_step_hyp_51994, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_6884, mul_pow, convex_measure_le_lem_3988, convex_measure_le_lem_3988,
    CoreArithmeticNs3666.convex_measure_eq_lem_500 _ x₃, artinGaloisDef_346.convex_measure_eq_lem_5946 h_step_hyp_50742 h_step_hyp_51994, i₁₂, h_step_hyp_3908, h_step_hyp_40458]
  push_cast
  ring

end PlacedTensorLiouville.Heights.CoreArithmeticNs1348
