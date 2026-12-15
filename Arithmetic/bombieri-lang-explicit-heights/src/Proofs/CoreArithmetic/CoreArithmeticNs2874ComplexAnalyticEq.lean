import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.CoreArithmeticNs2874

variable {N : ℕ}

private lemma complex_analytic_eq_lem_344 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : derivDef_60 f y v = derivDef_60 g y v := by
  unfold derivDef_60
  rw [h.fderiv.fderiv_eq]

private lemma core_arithmetic_prop_lem_600 {ψ : Space2 N → ℝ} (hψ : IsMatrixLinearNeZeroPred2 ψ) {y : Space2 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 ψ y :=
  (hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma core_arithmetic_eq_lem_14452 (hL : IsMatrixExistsPred148) {ψ : Space2 N → ℝ} (hψ : IsMatrixLinearNeZeroPred2 ψ) {y : Space2 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : Space2 N) : derivDef_60 ψ (c • y) (c • V) = derivDef_60 ψ y V := by
  set L : Space2 N →L[ℂ] Space2 N := c • ContinuousLinearMap.id ℂ (Space2 N) with h_log_abs_hyp_20
  have h_step_hyp_58444 : ∀ z, L z = c • z := fun z => by simp [h_log_abs_hyp_20]
  have hcomp : ψ ∘ L = ψ := funext fun z => by simp [h_step_hyp_58444, hψ.2 c z hc]
  have key := hL.2.1 (Space2 N) (Space2 N) ψ L y V (by rw [h_step_hyp_58444]; exact core_arithmetic_prop_lem_600 hψ (smul_ne_zero hc hy))
    (L.analyticAt y)
  rw [hcomp, L.fderiv, h_step_hyp_58444, h_step_hyp_58444] at key
  exact key.symm

private lemma core_arithmetic_eq_lem_6518 (hL : IsMatrixExistsPred148) {ψ : Space2 N → ℝ} (hψ : IsMatrixLinearNeZeroPred2 ψ) {y : Space2 N}
    (hy : y ≠ 0) (a : ℂ) (V : Space2 N) : derivDef_60 ψ y (a • y + V) = derivDef_60 ψ y V := by
  set Φ : ℂ × ℂ → Space2 N := fun q => (1 + q.1) • y + ((1 + q.1) * q.2) • V with hΦ
  set P : ℂ × ℂ → Space2 N := fun q => y + q.2 • V with hP
  have h_step_hyp_29972 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight y +
      ((1 + (0 : ℂ × ℂ).1) • ContinuousLinearMap.snd ℂ ℂ ℂ +
        (0 : ℂ × ℂ).2 • ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) := by
    have h1 : HasFDerivAt (fun q : ℂ × ℂ => 1 + q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (0 : ℂ × ℂ) :=
      (hasFDerivAt_fst).const_add 1
    exact (h1.smul_const y).add ((h1.mul hasFDerivAt_snd).smul_const V)
  have h_eq_hyp_4996 : HasFDerivAt P ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight V) (0 : ℂ × ℂ) :=
    (hasFDerivAt_snd.smul_const V).const_add y
  have hu : AnalyticAt ℂ (fun q : ℂ × ℂ => 1 + q.1) 0 := analyticAt_const.add analyticAt_fst
  have h_step_hyp_4078 : AnalyticAt ℂ Φ 0 :=
    (hu.smul analyticAt_const).add ((hu.mul analyticAt_snd).smul analyticAt_const)
  have hPa : AnalyticAt ℂ P 0 := analyticAt_const.add (analyticAt_snd.smul analyticAt_const)
  have h_step_hyp_7622 : Φ 0 = y := by simp [hΦ]
  have hP0 : P 0 = y := by simp [hP]
  have e1 := hL.2.1 (ℂ × ℂ) (Space2 N) ψ Φ 0 (a, 1) (by rw [h_step_hyp_7622]; exact core_arithmetic_prop_lem_600 hψ hy) h_step_hyp_4078
  have e2 := hL.2.1 (ℂ × ℂ) (Space2 N) ψ P 0 (a, 1) (by rw [hP0]; exact core_arithmetic_prop_lem_600 hψ hy) hPa
  rw [h_step_hyp_29972.fderiv, h_step_hyp_7622] at e1
  rw [h_eq_hyp_4996.fderiv, hP0] at e2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ψ ∘ Φ =ᶠ[𝓝 0] ψ ∘ P := by
    have coeff_ne_zero_of_val_lem : ∀ᶠ q : ℂ × ℂ in 𝓝 0, 1 + q.1 ≠ 0 :=
      (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simp)
    filter_upwards [coeff_ne_zero_of_val_lem] with q hq
    have : Φ q = (1 + q.1) • P q := by
      simp only [hΦ, hP, smul_add, mul_smul]
    simp only [Function.comp, this, hψ.2 _ _ hq]
  have matrix_linear_eq_lem_9940 := complex_analytic_eq_lem_344 matrix_linear_eq_of_mvpoly_poly_lem_12 (a, 1)
  simp at e1 e2
  rw [← e1, ← e2, matrix_linear_eq_lem_9940]

private lemma norm_le_lem_1186 (V : Space2 N) : ‖V‖ ^ 2 ≤ matrixNormSumDef V := by
  have h0 : 0 ≤ matrixNormSumDef V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hle : ‖V‖ ≤ Real.sqrt (matrixNormSumDef V) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖V j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖V‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef V) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = matrixNormSumDef V := Real.sq_sqrt h0

private lemma norm_le_lem_182 (c : ℂ) (y : Space2 N) : matrixNormSumDef (c • y) = ‖c‖ ^ 2 * matrixNormSumDef y := by
  simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma core_arithmetic_ne_zero_lem_284 (y : Space2 N) : star y ⬝ᵥ y = (matrixNormSumDef y : ℂ) := by
  simp only [dotProduct, matrixNormSumDef, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.conj_mul' (y i)

private lemma tensor_liouville_lt_lem_26 {y : Space2 N} (hy : y ≠ 0) : 0 < matrixNormSumDef y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have : 0 < ‖y i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem abs_ne_zero_lem_100 (hL : IsMatrixExistsPred148) (hG : CoreArithmeticStruct482) {N : ℕ} (ψ : Space2 N → ℝ)
    (hψ : IsMatrixLinearNeZeroPred2 ψ) : ∃ K : ℝ, ∀ y : Space2 N, y ≠ 0 → ∀ V, |derivDef_60 ψ y V| ≤ K * matrixNormDef y V := by
  set S : Set (Space2 N) := {y | matrixNormSumDef y = 1} with h_step_hyp_43226
  have h_step_hyp_41780 : Continuous (fun y : Space2 N => matrixNormSumDef y) := by
    unfold matrixNormSumDef; fun_prop
  have hS : IsCompact S := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq h_step_hyp_41780 continuous_const) ?_
    refine (isBounded_closedBall : Bornology.IsBounded (closedBall (0 : Space2 N) 1)).subset fun y hy => ?_
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ^ 2 ≤ 1 := (norm_le_lem_1186 y).trans (le_of_eq hy)
    nlinarith [norm_nonneg y]
  have hS0 : S ⊆ {0}ᶜ := fun y hy h0 => by
    simp only [mem_singleton_iff] at h0
    simp [h_step_hyp_43226, h0, matrixNormSumDef] at hy
  have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ ψ) y) {0}ᶜ :=
    (hψ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by simp)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hcont.mono hS0)
  have h_step_hyp_52550 : ∀ y ∈ S, ∀ W : Space2 N, |derivDef_60 ψ y W| ≤ M / 2 * matrixNormSumDef W := by
    intro y hy W
    set D := fderiv ℝ (fderiv ℝ ψ) y
    have h_le_hyp_7218 : ‖(I • W : Space2 N)‖ = ‖W‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    have h1 : |D W W| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs]; exact D.le_opNorm₂ W W
    have h2 : |D (I • W) (I • W)| ≤ ‖D‖ * ‖W‖ * ‖W‖ := by
      rw [← Real.norm_eq_abs, ← h_le_hyp_7218]; exact D.le_opNorm₂ _ _
    have hD : ‖D‖ ≤ M := hM y hy
    have hW := norm_le_lem_1186 W
    have h_le_hyp_790 : derivDef_60 ψ y W = (D W W + D (I • W) (I • W)) / 4 := rfl
    rw [h_le_hyp_790, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h3 : |D W W + D (I • W) (I • W)| ≤ 2 * (‖D‖ * ‖W‖ ^ 2) := by
      calc _ ≤ |D W W| + |D (I • W) (I • W)| := abs_add_le _ _
        _ ≤ _ := by nlinarith
    have h4 : ‖D‖ * ‖W‖ ^ 2 ≤ M * matrixNormSumDef W := by
      have : 0 ≤ ‖D‖ := norm_nonneg _
      calc ‖D‖ * ‖W‖ ^ 2 ≤ ‖D‖ * matrixNormSumDef W := mul_le_mul_of_nonneg_left hW this
        _ ≤ M * matrixNormSumDef W := mul_le_mul_of_nonneg_right hD ((sq_nonneg _).trans hW)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have h_mem_hyp_4354 : ∀ y ∈ S, ∀ V : Space2 N, |derivDef_60 ψ y V| ≤ M / 2 * matrixNormDef y V := by
    intro y hy V
    have hy0 : y ≠ 0 := fun h => hS0 hy (by simp [h])
    set a := star y ⬝ᵥ V
    set W := V - a • y with hW
    have hVW : V = a • y + W := by rw [hW]; abel
    have h_step_hyp_36826 : star y ⬝ᵥ W = 0 := by
      rw [hW, dotProduct_sub, dotProduct_smul, core_arithmetic_ne_zero_lem_284, show matrixNormSumDef y = 1 from hy]
      simp [a]
    have h_step_hyp_43902 : matrixNormDef y V = matrixNormSumDef W := by
      have := (hG N 0).2 y hy0
      have e := (this.2 W).2.2.2 1 a one_ne_zero
      rw [one_smul, one_smul, add_comm] at e
      rw [hVW, e]
      simp only [matrixNormDef, h_step_hyp_36826, norm_zero, show matrixNormSumDef y = 1 from hy]
      ring
    rw [h_step_hyp_43902, hVW, core_arithmetic_eq_lem_6518 hL hψ hy0]
    exact h_step_hyp_52550 y hy W
  refine ⟨M / 2, fun y hy V => ?_⟩
  have hp := tensor_liouville_lt_lem_26 hy
  set r := Real.sqrt (matrixNormSumDef y)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, hr.ne']
  have h_mem_hyp_4048 : c • y ∈ S := by
    show matrixNormSumDef (c • y) = 1
    rw [norm_le_lem_182]
    simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_pow,
      Real.sq_sqrt hp.le, r]
    exact inv_mul_cancel₀ hp.ne'
  have e1 := core_arithmetic_eq_lem_14452 hL hψ hy hc V
  have e2 := (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc
  rw [zero_smul, add_zero] at e2
  rw [← e1, ← e2]
  exact h_mem_hyp_4354 _ h_mem_hyp_4048 _

end Arithmetic2.Hyperbolic.CoreArithmeticNs2874
