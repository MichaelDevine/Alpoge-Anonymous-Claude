import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace MatrixLinearNs684

open Filter Topology Metric
open scoped ContDiff

def matrix_linear_eq_lem_192 (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def convexMeasureDef_26 (w : ℂ) : ℂ := -((matrix_linear_eq_lem_192 w : ℂ) * w⁻¹)

lemma norm_eq_zero_lem_12 {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : matrix_linear_eq_lem_192 w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma core_arithmetic_eq_of_norm_lem_34 {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : matrix_linear_eq_lem_192 w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma core_arithmetic_eq_lem_9322 : ContDiff ℝ ∞ matrix_linear_eq_lem_192 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma norm_abs_eq_zero_lem_2 : ContDiff ℝ ∞ convexMeasureDef_26 := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] convexMeasureDef_26 := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [convexMeasureDef_26, norm_eq_zero_lem_12 hu]
    exact contDiffAt_const.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (matrix_linear_eq_lem_192 u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp core_arithmetic_eq_lem_9322).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma core_arithmetic_eq_lem_14516 (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • convexMeasureDef_26 (ε⁻¹ • z)) :=
  (norm_abs_eq_zero_lem_2.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma core_arithmetic_eq_zero_lem_536 (w : ℂ) : 1 + w * convexMeasureDef_26 w = ((1 - matrix_linear_eq_lem_192 w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : matrix_linear_eq_lem_192 0 = 0 := norm_eq_zero_lem_12 (by simp)
    simp [convexMeasureDef_26, this]
  · simp only [convexMeasureDef_26]
    have : w * -((matrix_linear_eq_lem_192 w : ℂ) * w⁻¹) = -(matrix_linear_eq_lem_192 w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma core_arithmetic_ne_zero_of_norm_lem_2 {w : ℂ} (hw : 1 / 2 < ‖w‖) : Hyperbolic.derivDef_32 convexMeasureDef_26 w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : convexMeasureDef_26 =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [convexMeasureDef_26, core_arithmetic_eq_of_norm_lem_34 (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [Hyperbolic.derivDef_32, matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma cont_deriv_norm_le_lem : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖Hyperbolic.derivDef_32 convexMeasureDef_26 w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ convexMeasureDef_26 w :=
    norm_abs_eq_zero_lem_2.continuous_fderiv (by simp)
  have hg : Continuous fun w => Hyperbolic.derivDef_32 convexMeasureDef_26 w 1 := by
    unfold Hyperbolic.derivDef_32
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [core_arithmetic_ne_zero_of_norm_lem_2 (by linarith)]; simp

end MatrixLinearNs684

theorem MatrixLinearNs684 : IsArtinGaloisEqPred1278 := by
  intro _
  obtain ⟨B, hB0, hB⟩ := CoreArithmeticNs144.MatrixLinearNs684.cont_deriv_norm_le_lem
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact CoreArithmeticNs144.MatrixLinearNs684.core_arithmetic_eq_lem_14516 ε
  have key : 1 + z * (ε⁻¹ • CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z))
      = ((1 - CoreArithmeticNs144.MatrixLinearNs684.matrix_linear_eq_lem_192 (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, CoreArithmeticNs144.MatrixLinearNs684.core_arithmetic_eq_zero_lem_536]
  have hm := (CoreArithmeticNs144.MatrixLinearNs684.norm_abs_eq_zero_lem_2.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : Hyperbolic.derivDef_32 (fun z => ε⁻¹ • CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • Hyperbolic.derivDef_32 CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z) 1 := by
    rw [Hyperbolic.derivDef_32, Hyperbolic.derivDef_32, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [CoreArithmeticNs144.MatrixLinearNs684.matrix_linear_eq_lem_192]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖Hyperbolic.derivDef_32 CoreArithmeticNs144.MatrixLinearNs684.convexMeasureDef_26 (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, CoreArithmeticNs144.MatrixLinearNs684.core_arithmetic_eq_of_norm_lem_34]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs144
