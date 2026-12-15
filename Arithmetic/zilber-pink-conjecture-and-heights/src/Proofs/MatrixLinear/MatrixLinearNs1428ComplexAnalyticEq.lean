import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace MatrixLinearNs2372.MatrixLinearNs1428

private lemma complex_analytic_eq_of_matrix_lem_36 {m n : Type} (M : Matrix m n ℝ) (s : Set ℂ) : IsAnalyticMatrixMatrixEqPred ℝ (fun _ => M) s :=
  fun _ _ _ _ => analyticAt_const

private lemma matrix_eq_zero_lem_218 {m n : Type} (M : Matrix m n ℝ) (z v : ℂ) : convexMeasureDef_96 ℝ (fun _ => M) z v = 0 := by
  ext i j
  simp [convexMeasureDef_96]

private lemma matrix_linear_eq_of_matrix_lem_1216 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    convexMeasureDef_96 ℝ f z (-v) = -convexMeasureDef_96 ℝ f z v := by
  ext i j
  simp [convexMeasureDef_96]

private lemma matrix_linear_eq_of_matrix_lem_558 {m n : Type} (f : ℂ → Matrix m n ℝ) (z v : ℂ) :
    convexMeasureDef_96 ℝ (fun y => -f y) z v = -convexMeasureDef_96 ℝ f z v := by
  ext i j
  simp [convexMeasureDef_96, Matrix.neg_apply, fderiv_fun_neg]

private lemma deriv_eq_of_matrix_lem_4 {p : Type} [Fintype p] {M : ℂ → Matrix p p ℝ} {z : ℂ} (h : IsAnalyticMatrixMatrixEqPred ℝ M {z}) (v : ℂ) :
    fderiv ℝ (fun y => (M y).trace) z v = (convexMeasureDef_96 ℝ M z v).trace := by
  have hd : ∀ i ∈ (Finset.univ : Finset p), DifferentiableAt ℝ (fun y => M y i i) z :=
    fun i _ => (h i i z (Set.mem_singleton z)).differentiableAt
  simp only [Matrix.trace, Matrix.diag]
  rw [fderiv_fun_sum (A := fun i y => M y i i) hd]
  simp [convexMeasureDef_96]

private lemma matrix_linear_prop_of_matrix_inj_lem_4 {p r : Type} [Fintype p] [Fintype r] {H : Matrix p p ℝ} (B : Matrix p r ℝ) (hH : H.PosDef)
    (hB : Function.Injective B.mulVec) : (Bᵀ * H * B).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hB

private lemma matrix_linear_eq_of_matrix_lem_904 {p r : Type} [Fintype p] (val_fld_4958 : PolynomialRingsNs994) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : IsAnalyticMatrixMatrixEqPred ℝ H {z}) : IsAnalyticMatrixMatrixEqPred ℝ (fun y => Bᵀ * H y * B) {z} ∧
      ∀ v, convexMeasureDef_96 ℝ (fun y => Bᵀ * H y * B) z v = Bᵀ * convexMeasureDef_96 ℝ H z v * B := by
  obtain ⟨h1, -, -⟩ := val_fld_4958 ℝ ℂ {z}
  obtain ⟨a1, d1⟩ := h1 r p p (fun _ => Bᵀ) H (complex_analytic_eq_of_matrix_lem_36 _ _) hH
  obtain ⟨a2, d2⟩ := h1 r p r (fun y => Bᵀ * H y) (fun _ => B) a1 (complex_analytic_eq_of_matrix_lem_36 _ _)
  refine ⟨a2, fun v => ?_⟩
  rw [d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v, matrix_eq_zero_lem_218, matrix_eq_zero_lem_218]
  simp

private lemma matrix_linear_eq_of_matrix_det_lem_56 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (val_fld_4958 : PolynomialRingsNs994) (polynomial_rings_le_lem_644 : PolynomialRingsNs2000) {H : ℂ → Matrix p p ℝ} {z : ℂ} (B : Matrix p r ℝ)
    (hH : IsAnalyticMatrixMatrixEqPred ℝ H {z}) (diff_det_eq_of_matrix_lem_6 : (Bᵀ * H z * B).det ≠ 0) :
    IsAnalyticMatrixMatrixEqPred ℝ (fun y => matrix_linear_iff_of_submodule_lem_24 (H y) B) {z} ∧ ∀ v, convexMeasureDef_96 ℝ (fun y => matrix_linear_iff_of_submodule_lem_24 (H y) B) z v =
      B * (Bᵀ * H z * B)⁻¹ * Bᵀ * convexMeasureDef_96 ℝ H z v * (1 - matrix_linear_iff_of_submodule_lem_24 (H z) B) := by
  obtain ⟨h1, -, h3⟩ := val_fld_4958 ℝ ℂ {z}
  obtain ⟨aG, derivSumDef_2⟩ := matrix_linear_eq_of_matrix_lem_904 val_fld_4958 B hH
  have h_step_hyp_19452 : IsAnalyticMatrixMatrixEqPred ℝ (fun y => (Bᵀ * H y * B)⁻¹) {z} :=
    (h3 r _ aG).2.2 fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact diff_det_eq_of_matrix_lem_6
  obtain ⟨a1, d1⟩ := h1 p r r (fun _ => B) _ (complex_analytic_eq_of_matrix_lem_36 _ _) h_step_hyp_19452
  obtain ⟨a2, d2⟩ := h1 p r p _ (fun _ => Bᵀ) a1 (complex_analytic_eq_of_matrix_lem_36 _ _)
  obtain ⟨a3, d3⟩ := h1 p p p _ H a2 hH
  refine ⟨a3, fun v => ?_⟩
  have h_eq_hyp_7054 := (polynomial_rings_le_lem_644 ℝ ℂ r (fun y => Bᵀ * H y * B) z v aG diff_det_eq_of_matrix_lem_6).1
  show convexMeasureDef_96 ℝ (fun y => B * (Bᵀ * H y * B)⁻¹ * Bᵀ * H y) z v = _
  rw [d3 z (Set.mem_singleton z) v, d2 z (Set.mem_singleton z) v, d1 z (Set.mem_singleton z) v,
    matrix_eq_zero_lem_218, matrix_eq_zero_lem_218, h_eq_hyp_7054, derivSumDef_2]
  simp only [matrix_linear_iff_of_submodule_lem_24, Matrix.mul_sub, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

private lemma deriv_eq_of_matrix_inj_lem_2 {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (val_fld_4958 : PolynomialRingsNs994) (polynomial_rings_le_lem_644 : PolynomialRingsNs2000) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : IsAnalyticMatrixMatrixEqPred ℝ H {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, convexMeasureDef_96 ℝ H z w = H z * convexMeasureDef_96 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => detLogMatrixDef (H u) B) z w = (matrix_linear_iff_of_submodule_lem_24 (H z) B * convexMeasureDef_96 ℝ K z (I * w)).trace := by
  obtain ⟨-, -, h3⟩ := val_fld_4958 ℝ ℂ {z}
  obtain ⟨aG, derivSumDef_2⟩ := matrix_linear_eq_of_matrix_lem_904 val_fld_4958 B hH
  have h_lt_hyp_842 := (matrix_linear_prop_of_matrix_inj_lem_4 B hpos hB).det_pos
  have hdiff : DifferentiableAt ℝ (fun y => (Bᵀ * H y * B).det) z :=
    ((h3 r _ aG).1 z (Set.mem_singleton z)).differentiableAt
  have diff_on_diff_exists_lem_8 := (hdiff.hasFDerivAt.log h_lt_hyp_842.ne').fderiv
  simp only [detLogMatrixDef]
  rw [diff_on_diff_exists_lem_8, FunLike.coe_smul, Pi.smul_apply, (polynomial_rings_le_lem_644 ℝ ℂ r _ z w aG h_lt_hyp_842.ne').2, derivSumDef_2, hHK, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ h_lt_hyp_842.ne', one_mul]
  set A := convexMeasureDef_96 ℝ K z (I * w)
  rw [show (Bᵀ * H z * B)⁻¹ * (Bᵀ * (H z * A) * B) = ((Bᵀ * H z * B)⁻¹ * Bᵀ * H z * A) * B by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [matrix_linear_iff_of_submodule_lem_24, Matrix.mul_assoc]

private lemma deriv_eq_of_matrix_inj_lem {p r : Type} [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r] (val_fld_4958 : PolynomialRingsNs994) (polynomial_rings_le_lem_644 : PolynomialRingsNs2000) {H K : ℂ → Matrix p p ℝ} {z : ℂ}
    (B : Matrix p r ℝ) (hH : IsAnalyticMatrixMatrixEqPred ℝ H {z}) (hK : IsAnalyticMatrixMatrixEqPred ℝ K {z}) (hpos : (H z).PosDef)
    (hHK : ∀ w, convexMeasureDef_96 ℝ H z w = H z * convexMeasureDef_96 ℝ K z (I * w)) (hB : Function.Injective B.mulVec) (w : ℂ) :
    fderiv ℝ (fun u => (matrix_linear_iff_of_submodule_lem_24 (H u) B * convexMeasureDef_96 ℝ K u (I * w)).trace) z w =
      (matrix_linear_iff_of_submodule_lem_24 (H z) B * convexMeasureDef_96 ℝ K z (I * w) * (1 - matrix_linear_iff_of_submodule_lem_24 (H z) B) * convexMeasureDef_96 ℝ K z (I * w)).trace +
      (matrix_linear_iff_of_submodule_lem_24 (H z) B * convexMeasureDef_96 ℝ (fun u => convexMeasureDef_96 ℝ K u (I * w)) z w).trace := by
  obtain ⟨h1, h2, -⟩ := val_fld_4958 ℝ ℂ {z}
  have diff_det_eq_of_matrix_lem_6 := (matrix_linear_prop_of_matrix_inj_lem_4 B hpos hB).det_pos.ne'
  obtain ⟨absAbsDef_14, coeffDef_30⟩ := matrix_linear_eq_of_matrix_det_lem_56 val_fld_4958 polynomial_rings_le_lem_644 B hH diff_det_eq_of_matrix_lem_6
  have combinatorics_graph_le_lem_1364 := (h2 p p K hK (I * w)).1
  obtain ⟨AlgClosureLoc2, h_step_hyp_2270⟩ := h1 p p p _ _ absAbsDef_14 combinatorics_graph_le_lem_1364
  rw [deriv_eq_of_matrix_lem_4 AlgClosureLoc2, h_step_hyp_2270 z (Set.mem_singleton z), coeffDef_30, hHK, Matrix.trace_add]
  congr 1
  simp only [matrix_linear_iff_of_submodule_lem_24, Matrix.mul_assoc]

private lemma matrix_linear_prop_of_matrix_lem_226 {p : Type} {H : ℂ → Matrix p p ℝ} {z : ℂ} (h : ∀ᶠ u in 𝓝 z, (H u).PosDef) (v : ℂ) :
    (convexMeasureDef_96 ℝ H z v).IsSymm := by
  have hs : ∀ i j, (fun y => H y j i) =ᶠ[𝓝 z] fun y => H y i j := fun i j =>
    h.mono fun u hu => by simpa using hu.isHermitian.apply i j
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [convexMeasureDef_96, Matrix.of_apply]
  rw [(hs i j).fderiv_eq]

theorem matrix_eventually_lem_4 : artin_galois_eq_lem_4496 := by
  intro val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_16980 p r _ _ _ _ H K B u0 hH hK matrix_linear_eq_of_mvpoly_poly_lem_12 hB
  have polynomialRingsDef_784 : ∀ {F : ℂ → Matrix p p ℝ}, IsAnalyticMatrixMatrixEqPred ℝ F {u0} → ∀ᶠ u in 𝓝 u0, IsAnalyticMatrixMatrixEqPred ℝ F {u} := by
    intro F hF
    have h : ∀ i j, ∀ᶠ u in 𝓝 u0, AnalyticAt ℝ (fun x => F x i j) u := fun i j =>
      (hF i j u0 (Set.mem_singleton u0)).eventually_analyticAt
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)] with u hu
    intro i j x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact hu i j
  have h_step_hyp_38134 := (polynomialRingsDef_784 hH).and matrix_linear_eq_of_mvpoly_poly_lem_12
  have hφ : ∀ w, (fun u => fderiv ℝ (fun u => detLogMatrixDef (H u) B) u w) =ᶠ[𝓝 u0]
      fun u => (matrix_linear_iff_of_submodule_lem_24 (H u) B * convexMeasureDef_96 ℝ K u (I * w)).trace := fun w =>
    h_step_hyp_38134.mono fun u hu => deriv_eq_of_matrix_inj_lem_2 val_fld_4958 polynomial_rings_le_lem_644 B hu.1 hu.2.1 hu.2.2 hB w
  have h_eq_hyp_6838 : (H u0).PosDef := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.1
  have h_eq_hyp_7862 := matrix_linear_eq_of_mvpoly_poly_lem_12.self_of_nhds.2
  have h_step_hyp_7254 : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun u => detLogMatrixDef (H u) B) z w) u0 w =
      (matrix_linear_iff_of_submodule_lem_24 (H u0) B * convexMeasureDef_96 ℝ K u0 (I * w) * (1 - matrix_linear_iff_of_submodule_lem_24 (H u0) B) * convexMeasureDef_96 ℝ K u0 (I * w)).trace +
      (matrix_linear_iff_of_submodule_lem_24 (H u0) B * convexMeasureDef_96 ℝ (fun u => convexMeasureDef_96 ℝ K u (I * w)) u0 w).trace := fun w => by
    rw [(hφ w).fderiv_eq, deriv_eq_of_matrix_inj_lem val_fld_4958 polynomial_rings_le_lem_644 B hH hK h_eq_hyp_6838 h_eq_hyp_7862 hB w]
  have h_step_hyp_16344 : convexMeasureDef_96 ℝ (fun u => convexMeasureDef_96 ℝ K u (I * I)) u0 I = -convexMeasureDef_96 ℝ (fun u => convexMeasureDef_96 ℝ K u (I * 1)) u0 1 := by
    have h2 := ((val_fld_4958 ℝ ℂ {u0}).2.1 p p K hK I).2 u0 (Set.mem_singleton u0) 1
    simp only [Complex.I_mul_I, mul_one, matrix_linear_eq_of_matrix_lem_1216]
    rw [matrix_linear_eq_of_matrix_lem_558, h2]
  have hsym : ∀ w, (H u0 * convexMeasureDef_96 ℝ K u0 (I * w)).IsSymm := fun w => by
    rw [← h_eq_hyp_7862 w]
    exact matrix_linear_prop_of_matrix_lem_226 (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun u hu => hu.1) w
  obtain ⟨h_mem_hyp_2608, -⟩ := h_step_hyp_16980 p r (H u0) _ B h_eq_hyp_6838 (hsym 1) hB
  obtain ⟨h_diff_hyp, IsConvexMeasureExistsPred82⟩ := h_step_hyp_16980 p r (H u0) _ B h_eq_hyp_6838 (hsym I) hB
  have h_deriv_sum_hyp_4 : derivDef_38 (fun u => detLogMatrixDef (H u) B) u0 =
      (matrix_linear_iff_of_submodule_lem_24 (H u0) B * convexMeasureDef_96 ℝ K u0 (I * 1) * (1 - matrix_linear_iff_of_submodule_lem_24 (H u0) B) * convexMeasureDef_96 ℝ K u0 (I * 1)).trace +
      (matrix_linear_iff_of_submodule_lem_24 (H u0) B * convexMeasureDef_96 ℝ K u0 (I * I) * (1 - matrix_linear_iff_of_submodule_lem_24 (H u0) B) * convexMeasureDef_96 ℝ K u0 (I * I)).trace := by
    simp only [derivDef_38]
    rw [h_step_hyp_7254 1, h_step_hyp_7254 I, h_step_hyp_16344, Matrix.mul_neg, Matrix.trace_neg]
    ring
  refine ⟨h_deriv_sum_hyp_4 ▸ add_nonneg h_mem_hyp_2608 h_diff_hyp, fun h0 => ?_⟩
  rw [h_deriv_sum_hyp_4] at h0
  obtain ⟨C, hC⟩ := IsConvexMeasureExistsPred82 (by linarith)
  refine ⟨-C, ?_⟩
  rw [Complex.I_mul_I, matrix_linear_eq_of_matrix_lem_1216, Matrix.neg_mul] at hC
  rw [Matrix.mul_neg, ← hC, neg_neg]

end MatrixLinearNs2372.MatrixLinearNs1428
