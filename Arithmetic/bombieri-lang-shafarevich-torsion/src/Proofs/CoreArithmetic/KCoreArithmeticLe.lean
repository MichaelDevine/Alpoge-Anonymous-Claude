import Mathlib
import Proofs.CoreArithmetic.KMatrixLinear10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K

open Metric Set Module

noncomputable section

namespace CoreArithmeticNs820

theorem core_arithmetic_le_lem_104 (h0 : ConvexMeasureNs1902) {z : ℂ} (h1 : 7 / 10 ≤ z.im) (h2 : z.im ≤ 21) :
    1 / 10 ^ 11 ≤ ‖coreArithmeticDef_2286 z‖ ∧ ‖coreArithmeticDef_2286 z‖ ≤ 2 ∧ ‖coreArithmeticDef_660 z‖ ≤ 7 ∧ ‖coreArithmeticDef_14 z‖ ≤ 10 ^ 24 ∧ ‖coreArithmeticDef_2204 z‖ ≤ 10 ^ 36 ∧
      ‖core_arithmetic_le_lem_14 z‖ ≤ 10 ^ 12 := by
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := h0.2 z h1
  have core_arithmetic_ne_zero_lem_70 := Real.pi_gt_three
  have matrix_linear_le_lem_512 := Real.pi_lt_d4
  have q : ‖PolynomialRingsNs360.complexAnalyticDef_42 z‖ ≤ 1 / 20 := by
    rw [exp_norm_eq_lem_42, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have matrix_linear_eq_lem_662 : Real.exp 4 ≤ Real.exp (2 * Real.pi * z.im) := Real.exp_le_exp.2 (by nlinarith)
    have e1 : (5 / 2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
    rw [Real.exp_one_pow] at e1
    norm_num at e1
    linarith
  have t1 : ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ ≤ 1 := by
    rw [exp_norm_eq_lem_42, Real.exp_le_one_iff]
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    nlinarith
  have t2 : 1 / 3 ^ 22 ≤ ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ := by
    rw [exp_norm_eq_lem_42, Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos _)
    have : (z / 6).im = z.im / 6 := by simp
    rw [this]
    have matrix_linear_eq_lem_662 : Real.exp (2 * Real.pi * (z.im / 6)) ≤ Real.exp ((22 : ℕ) : ℝ) :=
      Real.exp_le_exp.2 (by push_cast; nlinarith)
    rw [← Real.exp_one_pow] at matrix_linear_eq_lem_662
    exact matrix_linear_eq_lem_662.trans (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22)
  have t0 : PolynomialRingsNs360.complexAnalyticDef_42 (z / 6) ≠ 0 := Complex.exp_ne_zero _
  have sum_eq_lem_1098 : ‖coreArithmeticDef_2286 z‖ = ‖coreArithmeticDef_2286 z / PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ * ‖PolynomialRingsNs360.complexAnalyticDef_42 (z / 6)‖ := by
    rw [← norm_mul, div_mul_cancel₀ _ t0]
  have mvpoly_poly_eq_lem_1986 := norm_le_lem_482 polynomial_rings_le_lem_1128
  have polynomial_rings_eq_lem_4406 := norm_le_lem_622 polynomial_rings_le_lem_1128
  have s1 : 1 / 10 ^ 11 ≤ ‖coreArithmeticDef_2286 z‖ := by
    rw [sum_eq_lem_1098]
    calc (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 * (1 / 3 ^ 22) := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) t2 (by norm_num) (norm_nonneg _)
  have s2 : ‖coreArithmeticDef_2286 z‖ ≤ 2 := by
    rw [sum_eq_lem_1098]
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul (by linarith) t1 (norm_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have witt_subspace_eq_lem_2272 : ‖(coreArithmeticDef_2286 z)⁻¹‖ ≤ 10 ^ 11 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [inv_eq_one_div]; exact s1)
  have P : ‖coreArithmeticDef_660 z‖ ≤ 7 := by linarith [norm_le_lem_482 a1]
  have Q : ‖coreArithmeticDef_482 z‖ ≤ 100 := by linarith [norm_le_lem_482 a2]
  have R : ‖coreArithmeticDef_1016 z‖ ≤ 1000 := by linarith [norm_le_lem_482 a3]
  refine ⟨s1, s2, P, ?_, ?_, ?_⟩
  · rw [show coreArithmeticDef_14 z = coreArithmeticDef_482 z * (coreArithmeticDef_2286 z)⁻¹ * (coreArithmeticDef_2286 z)⁻¹ by rw [coreArithmeticDef_14]; ring]
    exact (norm_le_lem_604 (norm_le_lem_604 Q witt_subspace_eq_lem_2272) witt_subspace_eq_lem_2272).trans (by norm_num)
  · rw [show coreArithmeticDef_2204 z = coreArithmeticDef_1016 z * (coreArithmeticDef_2286 z)⁻¹ * (coreArithmeticDef_2286 z)⁻¹ * (coreArithmeticDef_2286 z)⁻¹ by rw [coreArithmeticDef_2204]; ring]
    exact (norm_le_lem_604 (norm_le_lem_604 (norm_le_lem_604 R witt_subspace_eq_lem_2272) witt_subspace_eq_lem_2272) witt_subspace_eq_lem_2272).trans (by norm_num)
  · rw [show core_arithmetic_le_lem_14 z = coreArithmeticDef_660 z * (coreArithmeticDef_2286 z)⁻¹ by rw [core_arithmetic_le_lem_14]; ring]
    exact (norm_le_lem_604 P witt_subspace_eq_lem_2272).trans (by norm_num)

theorem norm_le_of_diff_on_diff_lem_2 {f : ℂ → ℂ} {z₀ z : ℂ} {M : ℝ} (hd : DifferentiableOn ℂ f (ball z₀ (1 / 20)))
    (hM : ∀ w ∈ ball z₀ (1 / 20), ‖f w‖ ≤ M) (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    ‖f z - f z₀‖ ≤ 40 * M / 10 ^ 62 := by
  have m0 := hM z₀ (mem_ball_self (by norm_num))
  have k := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * M) hd (fun w hw => by
    rw [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (f w) (f z₀), hM w hw]) (closedBall_subset_ball (by norm_num) hz)
  rw [dist_eq_norm] at k
  have := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz)
    (show 0 ≤ 2 * M / (1 / 20) by linarith [norm_nonneg (f z₀)])
  linarith

theorem artin_galois_eq_lem_7100 {x x' : ℂ → ℂ} {z₀ : ℂ} (hx : ∀ z ∈ ball z₀ (1 / 20), HasDerivAt x (x' z) z)
    (hd : DifferentiableOn ℂ x' (ball z₀ (1 / 20))) (hM : ∀ z ∈ ball z₀ (1 / 20), ‖x' z‖ ≤ 10 ^ 49)
    (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖) {z : ℂ} (hz : z ∈ closedBall z₀ (1 / 10 ^ 62)) :
    1 / 10 ^ 12 ≤ ‖x' z‖ ∧ ‖x z - x z₀‖ ≤ 10 ^ 49 * ‖z - z₀‖ ∧
      ∀ w ∈ closedBall z₀ (1 / 10 ^ 62), ‖z - w‖ ≤ 10 ^ 12 * ‖x z - x w‖ := by
  have artin_galois_le_lem_2234 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  refine ⟨?_, ?_, fun w hw => ?_⟩
  · have := norm_le_of_diff_on_diff_lem_2 hd hM hz
    have := norm_sub_norm_le (x' z₀) (x' z)
    rw [norm_sub_rev] at this
    linarith
  · exact (convex_ball z₀ (1 / 20)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hx w hw).hasDerivWithinAt) hM (mem_ball_self (by norm_num)) (artin_galois_le_lem_2234 hz)
  · have k := (convex_closedBall z₀ (1 / 10 ^ 62)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => x v - x' z₀ * v) (f' := fun v => x' v - x' z₀)
      (fun v core_arithmetic_eq_lem_15176 => ((hx v (artin_galois_le_lem_2234 core_arithmetic_eq_lem_15176)).fun_sub (hasDerivAt_const_mul (x' z₀))).hasDerivWithinAt)
      (fun v core_arithmetic_eq_lem_15176 => norm_le_of_diff_on_diff_lem_2 hd hM core_arithmetic_eq_lem_15176) hw hz
    have linear_recurrence_eq_lem_500 := norm_sub_le (x z - x w) (x z - x' z₀ * z - (x w - x' z₀ * w))
    rw [show x z - x w - (x z - x' z₀ * z - (x w - x' z₀ * w)) = x' z₀ * (z - w) by ring, norm_mul] at linear_recurrence_eq_lem_500
    have := mul_le_mul_of_nonneg_right hm (norm_nonneg (z - w))
    linarith [norm_nonneg (z - w)]

theorem abs_exists_lem_108 (h0 : ConvexMeasureNs1902) (hd : DerivStruct2) {z₀ : ℂ} (h1 : 3 / 4 ≤ z₀.im) (h2 : z₀.im ≤ 20) {x x' : ℂ → ℂ}
    (hx : ∀ z ∈ PolynomialRingsNs360.MatrixLinearNs4, HasDerivAt x (x' z) z ∧ DifferentiableAt ℂ x' z)
    (hM : ∀ z : ℂ, 7 / 10 ≤ z.im → z.im ≤ 21 → ‖x' z‖ ≤ 10 ^ 49) (hm : 1 / 10 ^ 11 ≤ ‖x' z₀‖)
    (hp : ∀ U, IsCoreArithmeticEqPred2632 (coreArithmeticDef_2084 U) 1 x)
    (matrix_eq_of_mvpoly_poly_lem_14 : ∀ U, InjOn x U → (∀ z ∈ U, x' z ≠ 0) →
      (InjOn coreArithmeticDef_14 U ∧ ∀ z ∈ U, coreArithmeticDef_2204 z ≠ 0) ∨ (InjOn coreArithmeticDef_2204 U ∧ ∀ z ∈ U, coreArithmeticDef_14 z ≠ 0)) :
    ∃ D, CoreArithmeticNs3006 D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U := by
  have artin_galois_le_lem_2234 : closedBall z₀ (1 / 10 ^ 62) ⊆ ball z₀ (1 / 20) := closedBall_subset_ball (by norm_num)
  have im : ∀ z ∈ ball z₀ (1 / 20), 7 / 10 ≤ z.im ∧ z.im ≤ 21 := by
    intro z hz
    have := abs_le.1 ((Complex.abs_im_le_norm (z - z₀)).trans (mem_ball_iff_norm.1 hz).le)
    rw [Complex.sub_im] at this
    constructor <;> linarith
  have hc : ∀ z ∈ ball z₀ (1 / 20), z ∈ PolynomialRingsNs360.MatrixLinearNs4 := fun z hz => by
    show 0 < z.im
    linarith [(im z hz).1]
  have ch := fun z hz => artin_galois_eq_lem_7100 (z := z) (fun z hz => (hx z (hc z hz)).1)
    (fun z hz => (hx z (hc z hz)).2.differentiableWithinAt) (fun z hz => hM z (im z hz).1 (im z hz).2) hm hz
  let u : ℂ → ℂ := fun z => (x z - x z₀) * 10 ^ 74
  let h : ℂ → ℝ := fun z => 1 - ((u z).re * (u z).re + (u z).im * (u z).im)
  have nu : ∀ z, ‖u z‖ = ‖x z - x z₀‖ * 10 ^ 74 := fun z => by simp [u]
  have hh : ∀ z, 0 < h z ↔ ‖u z‖ < 1 := fun z => by
    simp only [h]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sub_pos, sq_lt_one_iff₀ (norm_nonneg _)]
  have du : ∀ z ∈ PolynomialRingsNs360.MatrixLinearNs4, HasDerivAt u (x' z * 10 ^ 74) z :=
    fun z hz => ((hx z hz).1.sub_const _).mul_const _
  have matrix_linear_eq_lem_2250 : ContinuousOn u (closedBall z₀ (1 / 10 ^ 62)) :=
    fun z hz => (du z (hc z (artin_galois_le_lem_2234 hz))).continuousAt.continuousWithinAt
  have chh : ContinuousOn h (closedBall z₀ (1 / 10 ^ 62)) := by
    have a := Complex.continuous_re.comp_continuousOn matrix_linear_eq_lem_2250
    have b := Complex.continuous_im.comp_continuousOn matrix_linear_eq_lem_2250
    exact continuousOn_const.sub ((a.mul a).add (b.mul b))
  let U : Set ℂ := {z | z ∈ ball z₀ (1 / 10 ^ 62) ∧ 0 < h z}
  have hU : IsOpen U := val_lt_lem_294 isOpen_ball (chh.mono ball_subset_closedBall)
  have h_mem_hyp_1894 : ∀ z ∈ U, z ∈ closedBall z₀ (1 / 10 ^ 62) := fun z hz => ball_subset_closedBall hz.1
  have pre : CoreArithmeticNs228 (coreArithmeticDef_2084 U) 5 := by
    refine core_arithmetic_prop_lem_848 h0 hd hU (fun z hz => hc z (artin_galois_le_lem_2234 (h_mem_hyp_1894 z hz))) (matrix_eq_of_mvpoly_poly_lem_14 U ?_ fun z hz => ?_)
    · intro z hz w hw e
      have := (ch z (h_mem_hyp_1894 z hz)).2.2 w (h_mem_hyp_1894 w hw)
      rw [e, sub_self, norm_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    · exact norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (ch z (h_mem_hyp_1894 z hz)).1)
  have pu : IsCoreArithmeticEqPred2632 (coreArithmeticDef_2084 U) 1 u := core_arithmetic_eq_lem_146 (core_arithmetic_eq_lem_25582 (hp U) (core_arithmetic_eq_lem_9790 1 _)) (core_arithmetic_eq_lem_9790 0 _)
  obtain ⟨pr, pi⟩ := core_arithmetic_iff_lem_1048.1 pu
  have c := matrix_linear_exists_lem_198 (O := ball z₀ (1 / 10 ^ 62)) (nn := fun _ => 0) isClosed_closedBall ball_subset_closedBall chh
    continuousOn_const (fun z hz k => by
      have a := (ch z hz).2.2 z₀ (mem_closedBall_self (by norm_num))
      rw [hh, nu] at k
      rw [mem_ball_iff_norm]
      linarith) (fun R => isBounded_closedBall.subset fun z hz => hz.1)
  obtain ⟨D, hD, coreArithmeticDef_430⟩ := abelian_heights_le_lem h0 hd pre (by norm_num) (h := h) (nn := fun _ => 0)
    (core_arithmetic_prop_lem_12 (IsAbelianHeightsLePred24 2 1) ((pr.mul pr).add (pi.mul pi))) (IsAbelianHeightsLePred24 2 0) (fun z hz => hz.2) (fun _ => le_rfl) c (by
    refine ⟨fun _ => core_arithmetic_le_lem_14 z₀, fun _ => 1, fun _ => 1, z₀, ![fun z => (u z).re, fun z => (u z).im, fun _ => 0],
      core_arithmetic_eq_lem_9790 2 _, core_arithmetic_eq_lem_9790 2 _, core_arithmetic_eq_lem_9790 2 _, differentiableOn_const _, differentiableOn_const _, ?_, fun z hz => ?_⟩
    · intro i
      fin_cases i
      exacts [pr.mono (by norm_num), pi.mono (by norm_num), IsAbelianHeightsLePred24 2 0]
    have surjDef_24 := artin_galois_le_lem_2234 (h_mem_hyp_1894 z hz)
    obtain ⟨-, s2, P, G2, -, PolynomialRingsNs1248⟩ := core_arithmetic_le_lem_104 h0 (im z surjDef_24).1 (im z surjDef_24).2
    obtain ⟨-, -, -, -, core_arithmetic_eq_lem_10620, -, -, IsConvexMeasureLePred102, -⟩ := h0.1 z (hc z surjDef_24)
    have r1 : ‖core_arithmetic_le_lem_14 z - core_arithmetic_le_lem_14 z₀‖ ≤ 1 / 2 := (norm_le_of_diff_on_diff_lem_2
      (fun w hw => (h0.1 w (hc w hw)).2.2.2.2.2.2.2.1.differentiableAt.differentiableWithinAt)
      (fun w hw => (core_arithmetic_le_lem_104 h0 (im w hw).1 (im w hw).2).2.2.2.2.2) (h_mem_hyp_1894 z hz)).trans (by norm_num)
    have u1 := ((hh z).1 hz.2).le
    have matrix_linear_mem_lem_1776 : ‖z - z₀‖ ≤ 1 / 20 := (mem_ball_iff_norm.1 surjDef_24).le
    have o : ‖(1 : ℂ)‖ ≤ 1 := by simp
    refine ⟨by simp, by rw [mul_one]; linarith, ?_, (norm_le_lem_604 (norm_le_lem_604 matrix_linear_mem_lem_1776 s2) o).trans (by norm_num), fun e => ?_⟩
    · intro i
      fin_cases i
      exacts [(Complex.abs_re_le_norm _).trans u1, (Complex.abs_im_le_norm _).trans u1, by simp]
    have linear_recurrence_eq_lem_476 := ((hasDerivAt_id' z).sub_const z₀).fun_mul core_arithmetic_eq_lem_10620
    have linear_recurrence_eq_lem_486 := (linear_recurrence_eq_lem_476.mul_const 1).deriv
    have linear_recurrence_eq_lem_500 := (linear_recurrence_eq_lem_476.fun_mul (IsConvexMeasureLePred102.sub_const (core_arithmetic_le_lem_14 z₀))).deriv
    have polynomial_rings_le_lem_1080 : ‖coreArithmeticDef_2286 z * core_arithmetic_le_lem_14 z / 6‖ ≤ 2 * 10 ^ 12 := by
      have := norm_le_lem_604 s2 PolynomialRingsNs1248
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have h_ne_zero_hyp_1738 : ‖-(core_arithmetic_le_lem_14 z ^ 2 + coreArithmeticDef_14 z) / 12‖ ≤ 10 ^ 24 := by
      have := norm_le_lem_690 (norm_le_lem_604 PolynomialRingsNs1248 PolynomialRingsNs1248) G2
      rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
    have matrix_linear_eq_lem_4104 := norm_le_lem_690 (norm_le_lem_604 o s2) (norm_le_lem_604 matrix_linear_mem_lem_1776 (norm_le_lem_604 (norm_le_lem_604 norm_ne_zero_lem_22 s2) polynomial_rings_le_lem_1080))
    have mvpoly_poly_eq_lem_1986 := norm_le_lem_604 matrix_linear_eq_lem_4104 o
    have polynomial_rings_eq_lem_4406 := norm_le_lem_690 (norm_le_lem_604 matrix_linear_eq_lem_4104 r1) (norm_le_lem_604 (norm_le_lem_604 matrix_linear_mem_lem_1776 s2) (norm_le_lem_604 (norm_le_lem_604 norm_ne_zero_lem_22 s2) h_ne_zero_hyp_1738))
    rw [← linear_recurrence_eq_lem_486] at mvpoly_poly_eq_lem_1986
    rw [← linear_recurrence_eq_lem_500] at polynomial_rings_eq_lem_4406
    have polynomial_rings_eq_lem_3516 : |(coreArithmeticDef_1614 * coreArithmeticDef_660 z / 6 * e).im| ≤ 9 * ‖e‖ := by
      refine (Complex.abs_im_le_norm _).trans (norm_le_lem_604 ?_ le_rfl)
      have := norm_le_lem_604 norm_ne_zero_lem_22 P
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    have polynomial_rings_exists_lem_690 : 10 ^ 62 * ‖e‖ ≤ ‖x' z * 10 ^ 74 * e‖ := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := (ch z (h_mem_hyp_1894 z hz)).1
      simp only [norm_pow, Complex.norm_ofNat]
      linarith
    have core_arithmetic_le_lem_4402 := Complex.norm_le_abs_re_add_abs_im (x' z * 10 ^ 74 * e)
    rw [← deriv_eq_of_has_deriv_lem (du z (hc z surjDef_24)), ← deriv_eq_of_has_deriv_lem_10 (du z (hc z surjDef_24))] at core_arithmetic_le_lem_4402
    have val_fld_2500 := mul_le_mul_of_nonneg_right (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406) (norm_nonneg e)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [abs_nonneg (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) z e), norm_nonneg e])
  refine ⟨D, hD, fun z hz => ?_⟩
  rw [coreArithmeticDef_430]
  have surjDef_24 : z ∈ ball z₀ (1 / 10 ^ 62) := ball_subset_ball (by norm_num) hz
  refine ⟨surjDef_24, ?_⟩
  have := (ch z (ball_subset_closedBall surjDef_24)).2.1
  have := mem_ball_iff_norm.1 hz
  rw [hh, nu]
  linarith

end CoreArithmeticNs820

open CoreArithmeticNs820 in
theorem core_arithmetic_eq_lem_13172 : ConvexMeasureNs1902 → CoreArithmeticNs124 → DerivStruct2 → CoreArithmeticNs820 := by
  intro h0 _ hd z₀ h1 h2
  obtain ⟨s1, -⟩ := core_arithmetic_le_lem_104 h0 (z := z₀) (by linarith) (by linarith)
  have core_arithmetic_eq_lem_17954 : 6 * (1 / 10 ^ 11) ≤ ‖coreArithmeticDef_1614‖ * ‖coreArithmeticDef_2286 z₀‖ := mul_le_mul norm_le_lem_332 s1 (by norm_num) (norm_nonneg _)
  by_cases k : 1 ≤ ‖coreArithmeticDef_2204 z₀‖
  · refine abs_exists_lem_108 h0 hd h1 h2 (x := coreArithmeticDef_14) (x' := fun z => coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_2204 z / 3)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ core_arithmetic_eq_lem_192 fun U hi hn => Or.inl ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, core_arithmetic_eq_lem_10620, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d2, (core_arithmetic_eq_lem_10620.differentiableAt.const_mul _).fun_mul (d3.differentiableAt.fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, -, ArtinGaloisNs2546, -⟩ := core_arithmetic_le_lem_104 h0 a b
      have : ‖-coreArithmeticDef_2204 z / 3‖ ≤ 10 ^ 36 := by
        rw [norm_div, norm_neg]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_le_lem_604 (norm_le_lem_604 norm_ne_zero_lem_22 s2) this).trans (by norm_num)
    · simp only [norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
      nlinarith
  · have linear_recurrence_eq_lem_500 : 1 ≤ ‖coreArithmeticDef_14 z₀‖ := by
      by_contra linear_recurrence_eq_lem_500
      push Not at k linear_recurrence_eq_lem_500
      have matrix_linear_prop_of_submodule_lem_68 := (h0.1 z₀ (by show 0 < z₀.im; linarith)).2.2.1
      have a := norm_sub_le (coreArithmeticDef_14 z₀ ^ 3) (coreArithmeticDef_2204 z₀ ^ 2)
      rw [matrix_linear_prop_of_submodule_lem_68, norm_pow, norm_pow] at a
      simp only [Complex.norm_ofNat] at a
      linarith [pow_le_one₀ (n := 3) (norm_nonneg _) linear_recurrence_eq_lem_500.le, pow_le_one₀ (n := 2) (norm_nonneg _) k.le]
    refine abs_exists_lem_108 h0 hd h1 h2 (x := coreArithmeticDef_2204) (x' := fun z => coreArithmeticDef_1614 * coreArithmeticDef_2286 z * (-coreArithmeticDef_14 z ^ 2 / 2)) (fun z hz => ?_)
      (fun z a b => ?_) ?_ core_arithmetic_ne_zero_lem_70 fun U hi hn => Or.inr ⟨hi, fun z hz e => hn z hz (by simp [e])⟩
    · obtain ⟨-, -, -, -, core_arithmetic_eq_lem_10620, d2, d3, -⟩ := h0.1 z hz
      exact ⟨d3, (core_arithmetic_eq_lem_10620.differentiableAt.const_mul _).fun_mul
        ((d2.differentiableAt.fun_pow 2).fun_neg.div_const _)⟩
    · obtain ⟨-, s2, -, G2, -⟩ := core_arithmetic_le_lem_104 h0 a b
      have : ‖-coreArithmeticDef_14 z ^ 2 / 2‖ ≤ 10 ^ 48 / 2 := by
        have := norm_le_lem_604 G2 G2
        rw [norm_div, norm_neg, sq]; simp only [Complex.norm_ofNat]; linarith
      exact (norm_le_lem_604 (norm_le_lem_604 norm_ne_zero_lem_22 s2) this).trans (by norm_num)
    · have := one_le_pow₀ (n := 2) linear_recurrence_eq_lem_500
      simp only [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      nlinarith

end

end MatrixLinearNs610.K
