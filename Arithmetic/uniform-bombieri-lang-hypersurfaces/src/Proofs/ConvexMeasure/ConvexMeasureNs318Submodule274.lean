import Proofs.ConvexMeasure.ConvexMeasureNs656ConvexMeasureLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs318

open Arithmetic2.Hyperbolic Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs656
  Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ComplexAnalyticNs42

variable {n : ℕ}

def submoduleDef_274 (y : Space2 n) : ℝ := Real.smoothTransition (16 / 3 * (1 / 4 - matrixNormSumDef y))

theorem convex_measure_lt_lem_12 : ContDiff ℝ ∞ (submoduleDef_274 : Space2 n → ℝ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub cont_eq_lem_50))

theorem convex_measure_eq_zero_lem_334 {y : Space2 n} (hy : matrixNormSumDef y < 1 / 16) : submoduleDef_274 y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem convex_measure_eq_zero_lem_1026 {y : Space2 n} (hy : 1 / 4 ≤ matrixNormSumDef y) : submoduleDef_274 y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem deriv_eq_zero_lem_142 (y : Space2 n) : 0 ≤ submoduleDef_274 y ∧ submoduleDef_274 y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_eq_zero_lem_90 {y : Space2 n} (hy : matrixNormSumDef y < 1 / 16) : fderiv ℝ submoduleDef_274 y = 0 := by
  have h : (submoduleDef_274 : Space2 n → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    have ho : IsOpen {z : Space2 n | matrixNormSumDef z < 1 / 16} :=
      isOpen_lt (cont_eq_lem_50 (n := n)).continuous continuous_const
    filter_upwards [ho.mem_nhds hy] with z hz using convex_measure_eq_zero_lem_334 hz
  rw [h.fderiv_eq, fderiv_const_apply]

theorem deriv_norm_le_lem : ∃ K, 0 ≤ K ∧ ∀ y : Space2 n, ‖fderiv ℝ submoduleDef_274 y‖ ≤ K := by
  have hsupp : HasCompactSupport (submoduleDef_274 : Space2 n → ℝ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space2 n) 1) fun y hy => convex_measure_eq_zero_lem_1026 ?_
    have h1 : 1 < ‖y‖ := by simpa using hy
    nlinarith [norm_le_lem_1186 y]
  obtain ⟨K, hK⟩ := (convex_measure_lt_lem_12.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ)
  exact ⟨max K 0, le_max_right _ _, fun y => (hK y).trans (le_max_left _ _)⟩

def convex_measure_exists_lem_262 (P : Space2 n → ℂ) (y : Space2 n) : ℂ := (submoduleDef_274 y : ℂ) * cexp (1 / 2 * P y)

theorem convex_measure_eq_lem_922 (P : Space2 n → ℂ) {y : Space2 n} (hy : 1 / 4 < matrixNormSumDef y) :
    convex_measure_exists_lem_262 P =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {z : Space2 n | 1 / 4 < matrixNormSumDef z} := isOpen_lt continuous_const (cont_eq_lem_50 (n := n)).continuous
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [convex_measure_exists_lem_262, convex_measure_eq_zero_lem_1026 hz.le]

theorem convex_measure_mem_lem_374 {y : Space2 n} (hy : matrixNormSumDef y < 1) : y ∈ ball (0 : Space2 n) 1 := by
  rw [mem_ball_zero_iff]
  nlinarith [norm_le_lem_1186 y, norm_nonneg y]

theorem convex_measure_lt_lem_34 {P : Space2 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) : ContDiff ℝ ∞ (convex_measure_exists_lem_262 P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : matrixNormSumDef y < 1
  · have h_step_hyp_38010 : ContDiffAt ℝ ∞ P y := hP.contDiffAt (isOpen_ball.mem_nhds (convex_measure_mem_lem_374 hy))
    exact (ofRealCLM.contDiff.comp convex_measure_lt_lem_12).contDiffAt.mul
      ((contDiffAt_const.mul h_step_hyp_38010).cexp)
  · exact contDiffAt_const.congr_of_eventuallyEq (convex_measure_eq_lem_922 P (by linarith))

theorem exp_norm_le_lem_98 (j : Fin n) : ‖convexMeasureDef_898 j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = j
  · subst h; simp [convexMeasureDef_898]
  · simp [convexMeasureDef_898, h]

theorem deriv_exp_norm_le_lem_2 (z : ℂ) : ‖cexp (1 / 2 * z)‖ ^ 2 = Real.exp z.re := by
  rw [Complex.norm_exp, sq, ← Real.exp_add]
  congr 1
  simp
  ring

theorem deriv_norm_le_lem_16 {P : Space2 n → ℂ} (hP : ContDiffOn ℝ ∞ P (ball 0 1)) {y : Space2 n}
    (hy : y ∈ ball (0 : Space2 n) 1) (u : Space2 n) :
    ‖derivDef_32 (convex_measure_exists_lem_262 P) y u‖ ≤ ‖cexp (1 / 2 * P y)‖ * (‖derivDef_32 P y u‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖ * ‖u‖) := by
  have h_eq_hyp_4996 : HasFDerivAt P (fderiv ℝ P y) y :=
    ((hP.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hχ : HasFDerivAt (fun z => (submoduleDef_274 z : ℂ)) (ofRealCLM.comp (fderiv ℝ submoduleDef_274 y)) y :=
    ofRealCLM.hasFDerivAt.comp y ((convex_measure_lt_lem_12.differentiable (by simp)) y).hasFDerivAt
  have hE := (h_eq_hyp_4996.const_mul (1 / 2 : ℂ)).cexp
  have hg : HasFDerivAt (fun z => (submoduleDef_274 z : ℂ) * cexp (1 / 2 * P z)) _ y := hχ.mul hE
  set D := fderiv ℝ submoduleDef_274 y
  have key : derivDef_32 (convex_measure_exists_lem_262 P) y u = cexp (1 / 2 * P y) * ((submoduleDef_274 y : ℂ) / 2 * derivDef_32 P y u +
      (((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2) := by
    unfold derivDef_32
    rw [show convex_measure_exists_lem_262 P = fun z => (submoduleDef_274 z : ℂ) * cexp (1 / 2 * P z) from rfl, hg.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ofRealCLM_apply, smul_eq_mul]
    ring
  rw [key, norm_mul]
  gcongr
  have h1 : ‖(submoduleDef_274 y : ℂ) / 2 * derivDef_32 P y u‖ ≤ ‖derivDef_32 P y u‖ / 2 := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (deriv_eq_zero_lem_142 y).1]
    have := (deriv_eq_zero_lem_142 y).2
    have := norm_nonneg (derivDef_32 P y u)
    simp only [RCLike.norm_ofNat]
    nlinarith
  have ha : ‖((D u : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]; exact D.le_opNorm u
  have hb : ‖((D (I • u) : ℝ) : ℂ)‖ ≤ ‖D‖ * ‖u‖ := by
    rw [Complex.norm_real]
    calc ‖D (I • u)‖ ≤ ‖D‖ * ‖I • u‖ := D.le_opNorm _
      _ = ‖D‖ * ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : ‖(((D u : ℝ) : ℂ) + I * ((D (I • u) : ℝ) : ℂ)) / 2‖ ≤ ‖D‖ * ‖u‖ := by
    rw [norm_div]
    simp only [RCLike.norm_ofNat]
    have := norm_add_le ((D u : ℝ) : ℂ) (I * ((D (I • u) : ℝ) : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at this
    linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem exp_norm_le_of_deriv_lem {P : Space2 n → ℂ} {v : Space2 n → ℝ} {c K : ℝ} (hP : ContDiffOn ℝ ∞ P (ball 0 1))
    (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hK : ∀ y, ‖fderiv ℝ (submoduleDef_274 : Space2 n → ℝ) y‖ ≤ K)
    (h_step_hyp_25710 : ∀ y ∈ ball (0 : Space2 n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧ ∀ u, ‖derivDef_32 P y u‖ ≤ c * ‖y‖ * ‖u‖) :
    (∀ y j, ‖derivDef_32 (convex_measure_exists_lem_262 P) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (-v y) ≤ IsConvexMeasureLePred24 (Real.exp c * (c / 2 + K) ^ 2) y) ∧
    (∀ y, ‖convex_measure_exists_lem_262 P y‖ ^ 2 * Real.exp (-v y) ≤ Real.exp c) ∧ (∀ y, 1 / 4 ≤ matrixNormSumDef y → convex_measure_exists_lem_262 P y = 0) ∧
    ‖convex_measure_exists_lem_262 P 0‖ ^ 2 * Real.exp (-v 0) = 1 := by
  have hE : ∀ y ∈ ball (0 : Space2 n) 1, ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) ≤ Real.exp (c * ‖y‖ ^ 2) := by
    intro y hy
    rw [deriv_exp_norm_le_lem_2, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h_step_hyp_25710 y hy).1).2])
  have hy1 : ∀ y ∈ ball (0 : Space2 n) 1, ‖y‖ ^ 2 ≤ 1 := fun y hy => by
    have := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine ⟨fun y j => ?_, fun y => ?_, fun y hy => by simp [convex_measure_exists_lem_262, convex_measure_eq_zero_lem_1026 hy], ?_⟩
  · by_cases h1 : matrixNormSumDef y < 1
    · have hy := convex_measure_mem_lem_374 h1
      have hd := deriv_norm_le_lem_16 hP hy (convexMeasureDef_898 j)
      have hdP := (h_step_hyp_25710 y hy).2 (convexMeasureDef_898 j)
      have hax := exp_norm_le_lem_98 j
      have hny := norm_nonneg y
      have h_norm_hyp_46 : ‖derivDef_32 P y (convexMeasureDef_898 j)‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖ * ‖convexMeasureDef_898 j‖ ≤ c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖ := by
        have := norm_nonneg (fderiv ℝ (submoduleDef_274 : Space2 n → ℝ) y)
        have : c * ‖y‖ * ‖convexMeasureDef_898 j‖ ≤ c * ‖y‖ := mul_le_of_le_one_right (by positivity) hax
        nlinarith [norm_nonneg (convexMeasureDef_898 j)]
      have hsq : ‖derivDef_32 (convex_measure_exists_lem_262 P) y (convexMeasureDef_898 j)‖ ^ 2 ≤
          ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hd.trans (mul_le_mul_of_nonneg_left h_norm_hyp_46 (norm_nonneg _))) 2
      have matrix_linear_eq_lem_5150 : Real.exp (c * ‖y‖ ^ 2) ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
      have h_eq_hyp_1326 : ‖derivDef_32 (convex_measure_exists_lem_262 P) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (-v y) ≤
          Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖) ^ 2 := by
        calc ‖derivDef_32 (convex_measure_exists_lem_262 P) y (convexMeasureDef_898 j)‖ ^ 2 * Real.exp (-v y)
            ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖) ^ 2 * Real.exp (-v y) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = (‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y)) * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖) ^ 2 := by ring
          _ ≤ Real.exp c * (c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖) ^ 2 :=
              mul_le_mul_of_nonneg_right ((hE y hy).trans matrix_linear_eq_lem_5150) (sq_nonneg _)
      by_cases h2 : matrixNormSumDef y < 1 / 16
      · simp only [IsConvexMeasureLePred24, h2, ↓reduceIte]
        rw [deriv_eq_zero_lem_90 h2, norm_zero, add_zero] at h_eq_hyp_1326
        refine h_eq_hyp_1326.trans ?_
        have hn := norm_le_lem_1186 y
        have : (c * ‖y‖ / 2) ^ 2 ≤ (c / 2 + K) ^ 2 * matrixNormSumDef y := by
          have : (c * ‖y‖ / 2) ^ 2 = (c / 2) ^ 2 * ‖y‖ ^ 2 := by ring
          rw [this]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2) hn (by positivity) (by positivity)
        calc Real.exp c * (c * ‖y‖ / 2) ^ 2 ≤ Real.exp c * ((c / 2 + K) ^ 2 * matrixNormSumDef y) := by gcongr
          _ = Real.exp c * (c / 2 + K) ^ 2 * matrixNormSumDef y := by ring
      · simp only [IsConvexMeasureLePred24, h2, h1, ↓reduceIte]
        refine h_eq_hyp_1326.trans ?_
        have hy' : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 hy).le
        have : c * ‖y‖ / 2 + ‖fderiv ℝ submoduleDef_274 y‖ ≤ c / 2 + K := by
          have := hK y
          nlinarith
        gcongr
    · have h2 : ¬ matrixNormSumDef y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
      have hz : fderiv ℝ (convex_measure_exists_lem_262 P) y = 0 := by
        rw [(convex_measure_eq_lem_922 P (by linarith : (1 : ℝ) / 4 < matrixNormSumDef y)).fderiv_eq, fderiv_const_apply]
      simp only [IsConvexMeasureLePred24, h1, h2, ↓reduceIte, derivDef_32, hz]
      simp
  · by_cases h1 : matrixNormSumDef y < 1
    · have hy := convex_measure_mem_lem_374 h1
      have : ‖convex_measure_exists_lem_262 P y‖ ^ 2 ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 := by
        rw [convex_measure_exists_lem_262, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (deriv_eq_zero_lem_142 y).1]
        have := (deriv_eq_zero_lem_142 y)
        rw [mul_pow]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      calc ‖convex_measure_exists_lem_262 P y‖ ^ 2 * Real.exp (-v y) ≤ ‖cexp (1 / 2 * P y)‖ ^ 2 * Real.exp (-v y) :=
            mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ ≤ Real.exp (c * ‖y‖ ^ 2) := hE y hy
        _ ≤ Real.exp c := Real.exp_le_exp.2 (by nlinarith [hy1 y hy])
    · rw [show convex_measure_exists_lem_262 P y = 0 by simp [convex_measure_exists_lem_262, convex_measure_eq_zero_lem_1026 (by linarith : (1 : ℝ) / 4 ≤ matrixNormSumDef y)]]
      simp [Real.exp_nonneg]
  · have h0 : matrixNormSumDef (0 : Space2 n) = 0 := by simp [matrixNormSumDef]
    have hc0 := convex_measure_eq_zero_lem_334 (n := n) (y :=           0) (by rw [h0]; norm_num)
    have core_arithmetic_eq_of_has_deriv_lem_2 : (P 0).re = v 0 := by
      have := (h_step_hyp_25710 0 (mem_ball_self one_pos)).1
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
      linarith [abs_nonneg ((P 0).re - v 0),     abs_le.1 this]
    rw [convex_measure_exists_lem_262, hc0, Complex.ofReal_one, one_mul, deriv_exp_norm_le_lem_2, core_arithmetic_eq_of_has_deriv_lem_2, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs318
