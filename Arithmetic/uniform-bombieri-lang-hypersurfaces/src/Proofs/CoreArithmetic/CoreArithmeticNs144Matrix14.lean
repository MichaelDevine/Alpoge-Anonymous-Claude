import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace CoreArithmeticNs1352

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open Hyperbolic (Space2 matrixNormSumDef derivDef_60)

theorem matrixDef_14 {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem core_arithmetic_le_of_deriv_norm_lem (matrix_linear_eq_lem_7804 : ArtinGaloisNs206) {n : ℕ} (θ τ : Space2 n → ℝ) (y v : Space2 n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (h_ne_zero_hyp_2022 : 0 ≤ θ y) (h_le_hyp_10488 : θ y ≤ 1)
    (hP : 1 ≤ P) (h_le_hyp_8702 : 0 ≤ τ y) (h_step_hyp_31498 : τ y ≤ P)
    (h_deriv_norm_le_hyp_2 : ‖fderiv ℝ θ y‖ ≤ P) (h_deriv_norm_hyp_2 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (h_deriv_norm_le_hyp : ‖fderiv ℝ τ y‖ ≤ P) (h_deriv_norm_hyp : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    derivDef_60 (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * matrixNormSumDef v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have core_arithmetic_eq_lem_3242 : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have has_deriv_eq_lem_62 : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [core_arithmetic_eq_lem_3242]; simp; ring
  have h_step_hyp_19684 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have mvpoly_poly_tot_deg_le_lem_206 := (matrix_linear_eq_lem_7804.second.prop_fld_200 n (fun z => θ z ^ 3) τ 0 y v h_step_hyp_19684 hτ).2.2.2.2
  have h_step_hyp_36490 : derivDef_60 (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * derivDef_60 θ y v + 6 * θ y * ‖diffDerivDef θ y v‖ ^ 2 := by
    have := matrix_linear_eq_lem_7804.derivDef_60.2.2.1 (Space2 n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [has_deriv_eq_lem_62, core_arithmetic_eq_lem_3242] at this
    exact this
  have hr : diffDerivDef (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v := by
    have := matrix_linear_eq_lem_7804.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [core_arithmetic_eq_lem_3242] at this
    exact this
  rw [h_step_hyp_36490, hr] at mvpoly_poly_tot_deg_le_lem_206
  rw [mvpoly_poly_tot_deg_le_lem_206]
  have h_eq_hyp_4212 := (matrix_linear_eq_lem_7804.second.prop_fld_138 n θ θ y v).1
  have h_step_hyp_11564 := (matrix_linear_eq_lem_7804.second.prop_fld_138 n τ τ y v).1
  have h_eq_hyp_9246 := (matrix_linear_eq_lem_7804.first.bound n θ y v v).1
  have h_eq_hyp_590 := (matrix_linear_eq_lem_7804.first.bound n τ y v v).1
  have hN := (matrix_linear_eq_lem_7804.first.bound n θ y v v).2.2.1
  have core_arithmetic_eq_of_has_deriv_lem_2 : (((3 * θ y ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v * conj (diffDerivDef τ y v)).re ≤
      3 * θ y ^ 2 * (‖diffDerivDef θ y v‖ * ‖diffDerivDef τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖diffDerivDef θ y v‖
  set Y := ‖diffDerivDef τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have h_step_hyp_61424 : 0 ≤ X := norm_nonneg _
  have h_mem_hyp_2608 : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have h_le_hyp_14620 : X ≤ P * s := h_eq_hyp_9246.trans (mul_le_mul_of_nonneg_right h_deriv_norm_le_hyp_2 hs)
  have h_step_hyp_31808 : Y ≤ P * s := h_eq_hyp_590.trans (mul_le_mul_of_nonneg_right h_deriv_norm_le_hyp hs)
  have h_abs_le_hyp_86 : |derivDef_60 θ y v| ≤ P * s ^ 2 := h_eq_hyp_4212.trans (mul_le_mul_of_nonneg_right h_deriv_norm_hyp_2 (by positivity))
  have h_abs_le_hyp_198 : |derivDef_60 τ y v| ≤ P * s ^ 2 := h_step_hyp_11564.trans (mul_le_mul_of_nonneg_right h_deriv_norm_hyp (by positivity))
  have polynomial_rings_eq_lem_5864 : a ^ 3 ≤ a := by nlinarith [mul_nonneg h_ne_zero_hyp_2022 h_ne_zero_hyp_2022]
  have matrix_linear_eq_lem_2406 : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * derivDef_60 τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h_abs_le_hyp_198) (by positivity)).trans
      (mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_5864 hPs)
  have h_ne_zero_hyp_832 : derivDef_60 θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h_abs_le_hyp_86) h_le_hyp_8702).trans
      (mul_le_mul_of_nonneg_left h_step_hyp_31498 hPs)
  have t2 : 3 * a ^ 2 * derivDef_60 θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h_ne_zero_hyp_832 (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * derivDef_60 θ y v * T = 3 * a ^ 2 * (derivDef_60 θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ h_step_hyp_61424 h_le_hyp_14620 2
  have matrix_linear_le_lem_2088 : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 h_step_hyp_31498 h_le_hyp_8702 (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul h_le_hyp_14620 h_step_hyp_31808 h_mem_hyp_2608 (by positivity)
  have matrix_linear_lt_lem_352 : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * derivDef_60 τ y v + (3 * a ^ 2 * derivDef_60 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v * conj (diffDerivDef τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have matrix_linear_eq_lem_5150 : a ^ 3 * derivDef_60 τ y v + (3 * a ^ 2 * derivDef_60 θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v * conj (diffDerivDef τ y v)).re =
        a ^ 3 * derivDef_60 τ y v + 3 * a ^ 2 * derivDef_60 θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v * conj (diffDerivDef τ y v)).re := by ring
    have h_exp_le_hyp_34 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [matrix_linear_eq_lem_5150, h_exp_le_hyp_34]
    linarith [t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, core_arithmetic_eq_of_has_deriv_lem_2]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * matrixNormSumDef v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * matrixNormSumDef v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN h_ne_zero_hyp_2022) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * matrixNormSumDef v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * matrixNormSumDef v := by ring
  have : a ^ 3 * derivDef_60 τ y v + (3 * a ^ 2 * derivDef_60 θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * diffDerivDef θ y v * conj (diffDerivDef τ y v)).re ≤ 16 * P ^ 3 * a * matrixNormSumDef v :=
    hsum.trans hfin
  exact this

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred76 := by
  intro matrix_linear_eq_lem_7804 monoSumDef_2 n B Q τ hB hQ h_step_hyp_18422 hτ hpos
  obtain ⟨G, h_ne_zero_hyp_520, hG, h_le_hyp_2732, h_cont_hyp_150, h_step_hyp_18880, hκs, h_abs_hyp_142, h_step_hyp_27266, h_step_hyp_41528⟩ := monoSumDef_2 n B Q hB hQ h_step_hyp_18422
  have h_step_hyp_1302 : IsOpen B := hB.1
  obtain ⟨δ, hδ, h_step_hyp_56482⟩ := h_cont_hyp_150.exists_cthickening_subset_open h_step_hyp_1302 h_step_hyp_18880
  obtain ⟨θ, hθs, h_norm_le_hyp_48, h_step_hyp_8662, h_le_hyp_10488⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with h_eq_hyp_5796
  have h_supp_subset_hyp_26 : tsupport θ ⊆ W := by
    rw [tsupport, h_step_hyp_8662]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have h_cont_hyp_88 : IsCompact (closure W) :=
    (h_cont_hyp_150.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have h_step_hyp_11080 : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans h_step_hyp_56482
  have h_subset_hyp : W ⊆ B := subset_closure.trans h_step_hyp_11080
  have h_eq_hyp_3202 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have h_le_hyp_10086 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => h_norm_le_hyp_48 ⟨y, rfl⟩
  have h_step_hyp_19048 : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (h_subset_hyp (h_supp_subset_hyp_26 h)))
  set τ' : Space2 n → ℝ := fun z => θ z ^ 3 * τ z with h_step_hyp_7552
  have h_supp_subset_hyp_6 : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ h_supp_subset_hyp_26)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have h_step_hyp_62818 : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (h_step_hyp_1302.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (h_subset_hyp (h_supp_subset_hyp_6 h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have h_le_hyp_1556 : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (h_le_hyp_10086 y).1 3) (hpos y hy).le
    · simp [τ', h_step_hyp_19048 y hy]
  have h_step_hyp_26976 : IsCombinatoricsGraphEqPred20 W τ' :=
    ⟨h_step_hyp_62818, h_cont_hyp_88.of_isClosed_subset (isClosed_tsupport _) (h_supp_subset_hyp_6.trans subset_closure),
      h_supp_subset_hyp_6, h_le_hyp_1556⟩
  have h_zmod_eq_hyp_14 : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (h_le_hyp_10488 y).mp (subset_closure hy)
    simp [τ', this]
  have h_step_hyp_21644 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h_eq_hyp_8274 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, val_fld_5610⟩ := h_cont_hyp_88.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen h_step_hyp_1302 h_step_hyp_21644).mono h_step_hyp_11080)
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := h_cont_hyp_88.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen h_step_hyp_1302 h_eq_hyp_8274).continuousOn_fderiv_of_isOpen h_step_hyp_1302 le_rfl).mono h_step_hyp_11080)
  obtain ⟨MatrixLinearNs1582, val_fld_1626⟩ := h_cont_hyp_88.exists_bound_of_continuousOn (hτ.continuousOn.mono h_step_hyp_11080)
  obtain ⟨PolynomialRingsNs1868, val_fld_4990⟩ := h_cont_hyp_88.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨PolynomialRingsNs2338, val_fld_3622⟩ := h_cont_hyp_88.exists_bound_of_continuousOn
    ((hθs.fderiv_right h_eq_hyp_8274).continuous_fderiv (by simp)).continuousOn
  obtain ⟨PolynomialRingsNs2174, h_le_hyp_4848⟩ := h_cont_hyp_88.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono h_step_hyp_11080).inv₀ fun y hy => (hpos y (h_step_hyp_11080 hy)).ne')
  set P : ℝ := |C1| + |ArtinGaloisNs674| + |MatrixLinearNs1582| + |PolynomialRingsNs1868| + |PolynomialRingsNs2338| + 1 with h_step_hyp_50862
  have hPs := abs_nonneg C1; have := abs_nonneg ArtinGaloisNs674; have := abs_nonneg MatrixLinearNs1582
  have := abs_nonneg PolynomialRingsNs1868; have := abs_nonneg PolynomialRingsNs2338
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |PolynomialRingsNs2174| + 1 with h_step_hyp_8568
  have hD : 0 < D := by positivity
  clear_value D
  have h_eq_hyp_2388 : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have core_arithmetic_eq_lem_23628 := h_le_hyp_4848 y hy
    have h_step_hyp_46168 := hpos y (h_step_hyp_11080 hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h_step_hyp_46168)] at core_arithmetic_eq_lem_23628
    exact (inv_le_comm₀ h_step_hyp_46168 hD).mp (core_arithmetic_eq_lem_23628.trans (by linarith [le_abs_self PolynomialRingsNs2174]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, h_le_hyp_2732, h_eq_hyp_3202, h_cont_hyp_88, h_step_hyp_11080, h_step_hyp_26976, h_zmod_eq_hyp_14, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with h_step_hyp_22732
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with h_step_hyp_26958
  have hK0 : 0 ≤ K := by positivity
  have h_log_abs_le_hyp_24 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have h_mem_hyp_3146 : ∀ y ∈ B, ContDiffAt ℝ 2 h_ne_zero_hyp_520 y := fun y hy =>
    (hκs.contDiffAt (h_step_hyp_1302.mem_nhds hy)).of_le (by simp)
  have h_mem_hyp_124 : ∀ y ∈ B, ∀ v, derivDef_60 (fun z => K * h_ne_zero_hyp_520 z) y v = K * derivDef_60 h_ne_zero_hyp_520 y v := fun y hy v =>
    (matrix_linear_eq_lem_7804.second.prop_fld_200 n h_ne_zero_hyp_520 h_ne_zero_hyp_520 K y v (h_mem_hyp_3146 y hy) (h_mem_hyp_3146 y hy)).2.2.1
  refine ⟨fun z => K * h_ne_zero_hyp_520 z, contDiffOn_const.mul hκs, fun y hy => by simp [h_abs_hyp_142 y hy],
    fun y hy => ⟨mul_nonneg hK0 (h_step_hyp_27266 y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [h_mem_hyp_124 y hy v]; exact mul_nonneg hK0 ((h_step_hyp_27266 y hy).2 v)
  · have h_mem_hyp_1420 : y ∈ B \ G := ⟨h_subset_hyp hy.1, hy.2⟩
    have h1 := (h_step_hyp_41528 y h_mem_hyp_1420).1
    have : -(K * h_ne_zero_hyp_520 y) ≤ Real.log ε := by
      have : K * 1 ≤ K * h_ne_zero_hyp_520 y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * h_ne_zero_hyp_520 y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have h_mem_hyp_1420 : y ∈ B := h_subset_hyp hy.1
    have h_step_hyp_4652 : y ∈ closure W := subset_closure hy.1
    have h_cont_hyp_32 : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have h_step_hyp_18580 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (h_step_hyp_1302.mem_nhds h_mem_hyp_1420)).of_le (by simp)
    have hT := val_fld_1626 y h_step_hyp_4652
    rw [Real.norm_eq_abs] at hT
    have hbound := core_arithmetic_le_of_deriv_norm_lem matrix_linear_eq_lem_7804 θ τ y v P h_cont_hyp_32 h_step_hyp_18580 (h_le_hyp_10086 y).1 (h_le_hyp_10086 y).2 hP1
      (hpos y h_mem_hyp_1420).le (by linarith [le_abs_self (τ y), le_abs_self MatrixLinearNs1582])
      (by linarith [val_fld_4990 y h_step_hyp_4652, le_abs_self PolynomialRingsNs1868]) (by linarith [val_fld_3622 y h_step_hyp_4652, le_abs_self PolynomialRingsNs2338])
      (by linarith [val_fld_5610 y h_step_hyp_4652, le_abs_self C1]) (by linarith [val_fld_1540 y h_step_hyp_4652, le_abs_self ArtinGaloisNs674])
    have hN : 0 ≤ matrixNormSumDef v := le_trans (sq_nonneg _) (matrix_linear_eq_lem_7804.first.bound n θ y v v).2.2.1
    have mvpoly_poly_supp_mem_lem_114 := matrixDef_14 (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (h_le_hyp_10086 y).1
      hKM
    have hlv := (h_step_hyp_41528 y ⟨h_mem_hyp_1420, hy.2⟩).2 v
    rw [h_mem_hyp_124 y h_mem_hyp_1420 v]
    have e1 : D⁻¹ * K * θ y ^ 3 * matrixNormSumDef v ≤ τ' y * (K * derivDef_60 h_ne_zero_hyp_520 y v) := by
      have h := mul_le_mul (h_eq_hyp_2388 y h_step_hyp_4652) hlv hN (hpos y h_mem_hyp_1420).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (h_le_hyp_10086 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right mvpoly_poly_supp_mem_lem_114 hN
    have : derivDef_60 τ' y v ≤ M * θ y * matrixNormSumDef v := by
      simpa [h_step_hyp_22732] using hbound
    nlinarith [e1, e2, this]

end CoreArithmeticNs1352

theorem CoreArithmeticNs1352 : IsCoreArithmeticEqPred76 := CoreArithmeticNs1352.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
