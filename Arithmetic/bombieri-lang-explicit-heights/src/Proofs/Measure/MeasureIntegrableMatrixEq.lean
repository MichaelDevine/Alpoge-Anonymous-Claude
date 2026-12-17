import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureIntegrableNs31

open aux_sym_5167.AuxNs5459

variable {N n : ℕ}

private lemma complex_norm_eq_lem_46 (z : ℂ) : aux_sym_3547 (fun w : ℂ => ‖w‖ ^ 2) z 1 = 1 := by
  unfold aux_sym_3547
  rw [fderiv_norm_sq, ← FunLike.coe_smul, ContinuousLinearMap.fderiv]
  simp only [smul_apply, smul_eq_mul, mul_one]
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp
  norm_num

theorem integrable_complex_lem_9 (h_step_40221 : integralComplexDistDef) :
    IntegrableOn (fun z : ℂ => 2 / Real.pi * (-Real.log ‖z‖)) (ball 0 1) := by
  by_contra h
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
    fun z _ => (contDiff_norm_sq ℝ).contDiffAt
  have key := h_step_40221.1 _ hu
  have h1 : Real.circleAverage (fun w : ℂ => ‖w‖ ^ 2) 0 1 = 1 :=
    Real.circleAverage_const_on_circle fun w hw => by simp at hw; simp [hw]
  simp only [complex_norm_eq_lem_46, mul_one] at key
  rw [integral_undef h, h1] at key
  norm_num at key

private lemma matrix_eq_lem_324 (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ) (y V : AuxStruct22 N) :
    C.aux_sym_198 δ φ y V - C.aux_sym_198 0 φ y V = δ * (aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V + aux_decl_566 y V) := by
  unfold aux_sym_1527.aux_sym_198
  ring

private lemma matrix_complex_lem_21 : Continuous fun p : (Fin N → Fin N → ℂ) × AuxStruct22 N => aux_sym_1413 (Matrix.of p.1) p.2 := by
  simp only [aux_sym_1413, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
  fun_prop

private lemma continuous_lem_203 (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) (δ : ℝ) {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    ContinuousOn (fun z => C.aux_sym_198 δ φ (X z) (deriv X z)) (closedBall 0 1) := by
  obtain ⟨H, h_step_3871, h_step_26561⟩ := (aux_sym_9179 N n C δ φ hφ).1
  have hcomp : ContinuousOn (fun z => H (X z)) (closedBall 0 1) := h_step_3871.comp hX.continuousOn hXC
  refine (matrix_complex_lem_21.comp_continuousOn (hcomp.prodMk hX.deriv.continuousOn)).congr fun z hz => ?_
  exact ((h_step_26561 (X z) (hXC z hz)).2 (deriv X z))

private lemma integrable_deriv_of_complex_lem_10 (aux_sym_9179 : aux_decl_748) (h_step_40221 : integralComplexDistDef) (C : aux_sym_1527 N n) (δ : ℝ)
    {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    IntegrableOn (fun z => 2 / Real.pi * (-Real.log ‖z‖) * C.aux_sym_198 δ φ (X z) (deriv X z)) (ball 0 1) := by
  have hc := continuous_lem_203 aux_sym_9179 C δ hφ hX hXC
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  refine (integrable_complex_lem_9 h_step_40221).mul_bdd
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) (c := M) ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun z hz => hM z (ball_subset_closedBall hz))

theorem le_of_complex_dist_lem_6 (aux_sym_9179 : aux_decl_748) (h_step_28269 : sum_aux_7) (h_step_40221 : integralComplexDistDef) (C : aux_sym_1527 N n)
    {δ : ℝ} (hδ : 0 ≤ δ) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060) :
    C.integralComplexDerivDef_2 0 φ X ≤ C.integralComplexDerivDef_2 δ φ X := by
  unfold aux_sym_1527.integralComplexDerivDef_2
  refine setIntegral_mono_on (integrable_deriv_of_complex_lem_10 aux_sym_9179 h_step_40221 C 0 hφ hX hXC)
    (integrable_deriv_of_complex_lem_10 aux_sym_9179 h_step_40221 C δ hφ hX hXC) measurableSet_ball fun z hz => ?_
  have aux_sym_5417 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (le_of_lt (by simpa using hz))
  have hw : 0 ≤ 2 / Real.pi * (-Real.log ‖z‖) := mul_nonneg (by positivity) (by linarith)
  have hy := hXC z (ball_subset_closedBall hz)
  have hq : 0 ≤ aux_sym_1413 (Matrix.of (C.aux_sym_3533 (X z))) (deriv X z) :=
    (Complex.nonneg_iff.1 ((C.aux_sym_2840.2.1 (X z) hy).1.dotProduct_mulVec_nonneg (deriv X z))).1
  have hf : 0 ≤ aux_decl_566 (X z) (deriv X z) := (((h_step_28269 N 0).2 (X z) hy.1).2 (deriv X z)).2.1
  have hd := matrix_eq_lem_324 C δ φ (X z) (deriv X z)
  have h2 : C.aux_sym_198 0 φ (X z) (deriv X z) ≤ C.aux_sym_198 δ φ (X z) (deriv X z) := by
    nlinarith [mul_nonneg hδ (add_nonneg hq hf)]
  exact mul_le_mul_of_nonneg_left h2 hw

theorem log_le_of_complex_dist_lem (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) {φ : AuxStruct22 N → ℝ} (hφ : auxDef_262 φ)
    {X : ℂ → AuxStruct22 N} {b : ℂ → Fin n → AuxStruct22 N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hF : ∀ z ∈ closedBall (0 : ℂ) 1, C.AuxNs564 (X z) (Fin.cons (X z) (b z)))
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1 ∧
      Real.exp (-φ (X z)) ≤ aux_decl_156 (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N)) :
    -Real.log (aux_decl_156 (Fin.cons (X 0) (b 0) : Fin (n + 1) → AuxStruct22 N)) + (n + 1) * Real.log (aux_sym_1914 (X 0)) ≤
      φ (X 0) + C.integralComplexDerivDef_2 0 φ X := by
  have hB : AnalyticOnNhd ℂ (fun z => (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N)) (closedBall 0 1) := by
    intro z hz
    refine analyticAt_pi_iff.2 fun a => ?_
    refine Fin.cases ?_ (fun j => ?_) a
    · simpa using hX z hz
    · simpa using (analyticAt_pi_iff.1 (hb z hz)) j
  have hchar := (aux_sym_9179 N n C 0 φ hφ).2.2.2 X _ hX hB hF
  have hP : ∀ z ∈ sphere (0 : ℂ) |1|,
      0 ≤ aux_sym_1459 0 φ (X z) (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N) := by
    intro z hz
    rw [abs_one] at hz
    obtain ⟨h1, h2⟩ := hS z hz
    have hg : 0 < aux_decl_156 (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N) := lt_of_lt_of_le (Real.exp_pos _) h2
    have : -φ (X z) ≤ Real.log (aux_decl_156 (Fin.cons (X z) (b z) : Fin (n + 1) → AuxStruct22 N)) :=
      (Real.le_log_iff_exp_le hg).2 h2
    simp only [aux_sym_1459, h1, Real.log_one]
    linarith
  have hav := Real.circleAverage_nonneg_of_nonneg hP
  rw [hchar]
  simp only [aux_sym_1459, add_zero, one_mul, sub_zero] at hav ⊢
  linarith

end aux_sym_5167.AuxNs5459.MeasureIntegrableNs31
