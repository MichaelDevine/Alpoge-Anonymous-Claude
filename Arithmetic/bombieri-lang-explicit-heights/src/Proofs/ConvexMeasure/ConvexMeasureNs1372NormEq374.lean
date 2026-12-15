import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1372

open Arithmetic2.Hyperbolic

variable {N n : ℕ}

private lemma norm_eq_lem_374 (z : ℂ) : derivDef_60 (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold derivDef_60
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem integrable_log_norm_eq_lem_4 (h_step_hyp_45564 : IsLogNormIntegralMemPred) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := h_step_hyp_45564.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [norm_eq_lem_374, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma matrix_eq_lem_2834 (C : MatrixLinearClassesNs N n) (δ : ℝ) (φ : Space2 N → ℝ) (y V : Space2 N) :
    C.sum_eq_lem_32 δ φ y V - C.sum_eq_lem_32 0 φ y V = δ * (convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V + matrixNormDef y V) := by
  unfold MatrixLinearClassesNs.sum_eq_lem_32
  ring

private lemma matrix_eq_of_cont_lem_2 : Continuous fun p : (Fin N → Fin N → ℂ) × Space2 N => convexMeasureDef_116 (Matrix.of p.1) p.2 := by
  simp only [convexMeasureDef_116, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma cont_eq_lem_350 (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) (δ : ℝ) {φ : Space2 N → ℝ}
    (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    ContinuousOn (fun z => C.sum_eq_lem_32 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_ne_zero_hyp_124, h_matrix_mem_hyp_2⟩ := (formHeight N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_ne_zero_hyp_124.comp hX.continuousOn hXC
  refine (matrix_eq_of_cont_lem_2.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_matrix_mem_hyp_2 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrable_deriv_eq_of_analytic_lem_12 (formHeight : IsContMatrixAbsExistsPred2) (h_step_hyp_45564 : IsLogNormIntegralMemPred) (C : MatrixLinearClassesNs N n) (δ : ℝ)
    {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.sum_eq_lem_32 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := cont_eq_lem_350 formHeight C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (integrable_log_norm_eq_lem_4 h_step_hyp_45564).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem convex_measure_le_of_analytic_lem (formHeight : IsContMatrixAbsExistsPred2) (h_eq_hyp_4872 : CoreArithmeticStruct482) (h_step_hyp_45564 : IsLogNormIntegralMemPred) (C : MatrixLinearClassesNs N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ) {X : ℂ → Space2 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_linear_nonempty_lem_12) :
    C.derivLogNormDef 0 φ X ≤ C.derivLogNormDef δ φ X := by
  unfold MatrixLinearClassesNs.derivLogNormDef
  refine setIntegral_mono_on (integrable_deriv_eq_of_analytic_lem_12 formHeight h_step_hyp_45564 C 0 hφ hX hXC)
    (integrable_deriv_eq_of_analytic_lem_12 formHeight h_step_hyp_45564 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have diff_on_diff_exists_lem_8 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.artin_galois_prop_lem_800.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ matrixNormDef (X z) (deriv X z) := (((h_eq_hyp_4872 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_eq_lem_2834 C δ φ (X z) (deriv X z)
  have h2 : C.sum_eq_lem_32 0 φ (X z) (deriv X z) ≤ C.sum_eq_lem_32 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem log_prop_of_analytic_exp_lem (formHeight : IsContMatrixAbsExistsPred2) (C : MatrixLinearClassesNs N n) {φ : Space2 N → ℝ} (hφ : IsMatrixLinearNeZeroPred2 φ)
    {X : ℂ → Space2 N} {b : ℂ → Fin n → Space2 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, matrixNormSumDef (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ matrixMatrixDef_4 (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N)) :
    -Real.log (matrixMatrixDef_4 (Fin.cons (X 0) (b 0) : Fin (n + 1) → Space2 N)) + (n + 1) * Real.log (matrixNormSumDef (X 0)) ≤
      φ (X 0) + C.derivLogNormDef 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (formHeight N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ logDef_16 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < matrixMatrixDef_4 (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (matrixMatrixDef_4 (Fin.cons (X z) (b z) : Fin (n + 1) → Space2 N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [logDef_16, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [logDef_16, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs1372
