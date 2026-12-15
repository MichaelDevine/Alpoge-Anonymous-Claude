import Mathlib
import Proofs.ComplexAnalytic.CoreArithmeticNs888AbsSumLe
import Proofs.CoreArithmetic.CoreArithmeticNs888CoreArithmeticEq
import Proofs.ComplexAnalytic.PComplexAnalyticNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem exp_eq_lem_92 (u : ℂ) (y : ℝ) :
    complexAnalyticDef_42 (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * complexAnalyticDef_42 u := by
  unfold complexAnalyticDef_42
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem exp_le_lem_362 {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, h_mem_hyp_2608, hY⟩ := exp_norm_le_lem_108 hε
  refine ⟨Y, h_mem_hyp_2608, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [exp_norm_eq_lem_42, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem log_norm_eq_lem_14 (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    complexAnalyticDef_42 (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have diff_on_diff_exists_lem_8 : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [diff_on_diff_exists_lem_8]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold complexAnalyticDef_42
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem log_norm_le_lem_2 {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, complexAnalyticDef_42 u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, log_norm_eq_lem_14 q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, log_norm_eq_lem_14 q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem core_arithmetic_ne_zero_lem_274 (e : ℕ+) {f : CoreArithmeticNs16} (hf : f ≠ 0) : matrix_linear_ne_zero_lem_412 e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), polynomial_rings_eq_lem_74 f (s ^ (e : ℕ)) = 0 := by
    have h0 := ComplexAnalyticNs142.tendsto_ne_zero_lem_12 e f
    rw [h] at h0
    filter_upwards [h0.symm.trans sum_mem_lem_1936] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (ComplexAnalyticNs142.tendsto_eq_lem_64 e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (ComplexAnalyticNs142.core_arithmetic_eventually_lem_118 f (hfg.trans h3))
  · have h4 := (ComplexAnalyticNs142.tendsto_ne_lem_14 e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, det_eq_lem_132⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact det_eq_lem_132 hs1

theorem convex_measure_exists_lem_396 {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose MatrixLinearNs2220 h_sum_hyp_130 using hB
  choose coreArithmeticDef_926 h_eq_hyp_658 h_eq_hyp_9468 using hY
  obtain ⟨B, hB⟩ := abs_sum_le_lem_28 Finset.univ MatrixLinearNs2220
  let s : Finset ℝ := insert 1 (Finset.univ.image coreArithmeticDef_926)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(h_sum_hyp_130 k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact h_eq_hyp_658 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (h_eq_hyp_9468 k q hq)

def diffOnDiffDef {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    ArtinGaloisNs1844 n where
  e := e
  φ := φ
  B := Classical.choose hb
  sumDef_200 := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  val_fld_6608 := (Classical.choose_spec (Classical.choose_spec hb)).1
  prop_fld_328 := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem core_arithmetic_le_of_diff_on_diff_lem_2 (φ : CoreArithmeticNs16) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ h_step_hyp_14964 : ℝ, ∀ core_arithmetic_le_lem_1694 : ℝ, h_step_hyp_14964 ≤ core_arithmetic_le_lem_1694 →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 φ ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 φ ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 φ ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := ComplexAnalyticNs142.core_arithmetic_exists_of_abs_lem φ
  set polynomial_rings_lt_lem_158 := polynomial_rings_eq_lem_74 φ 0 with h_step_hyp_47670
  have hw0 : polynomial_rings_lt_lem_158 = ev φ := (ComplexAnalyticNs142.core_arithmetic_exists_lem_1244 φ).symm
  set δ : ℝ := if e' = 0 then polynomial_rings_lt_lem_158.im / 2 else 1 with hδ
  have h_lt_hyp_178 : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (polynomial_rings_eq_lem_74 φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖polynomial_rings_eq_lem_74 φ x - polynomial_rings_lt_lem_158‖ < δ := by
    have hc0 : ContinuousAt (polynomial_rings_eq_lem_74 φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds polynomial_rings_lt_lem_158 h_lt_hyp_178)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨h_step_hyp_12386, -, h_step_hyp_59806⟩ := exp_le_lem_362 (lt_min hr one_pos)
  refine ⟨max h_step_hyp_12386 (|polynomial_rings_lt_lem_158.im| + 2), fun core_arithmetic_le_lem_1694 hy1 => ?_⟩
  set h_step_hyp_18308 := Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) with h_step_hyp_11174
  have h_le_hyp_10326 : h_step_hyp_18308 < min r 1 := h_step_hyp_59806 core_arithmetic_le_lem_1694 (le_trans (le_max_left _ _) hy1)
  have h_lt_hyp_894 : 0 < h_step_hyp_18308 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((h_step_hyp_18308 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h_lt_hyp_894]
    rw [mem_ball, dist_zero_right] at hq
    have : h_step_hyp_18308 * ‖q‖ ≤ h_step_hyp_18308 * 1 := mul_le_mul_of_nonneg_left hq.le h_lt_hyp_894.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694)‖ + ‖polynomial_rings_lt_lem_158‖ + δ, fun q hq => ?_⟩, ⟨δ, h_lt_hyp_178, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)‖ ≤ ‖polynomial_rings_lt_lem_158‖ + ‖polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q) - polynomial_rings_lt_lem_158‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) + polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694)‖ + ‖polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q) - polynomial_rings_lt_lem_158).im| ≤ ‖polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q) - polynomial_rings_lt_lem_158‖ :=
      Complex.abs_im_le_norm _
    have core_arithmetic_eq_of_has_deriv_lem : ((e' : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) + polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)).im =
        e' * core_arithmetic_le_lem_1694 + (polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)).im := by simp
    rw [core_arithmetic_eq_of_has_deriv_lem]
    have h4 : polynomial_rings_lt_lem_158.im - δ ≤ (polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q)).im := by
      have h5 := neg_abs_le (polynomial_rings_eq_lem_74 φ ((h_step_hyp_18308 : ℂ) * q) - polynomial_rings_lt_lem_158).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have prop_fld_1140 : δ = polynomial_rings_lt_lem_158.im / 2 := by simp only [hδ, if_pos he]
      rw [prop_fld_1140] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have prop_fld_1140 : δ = 1 := by simp only [hδ, if_neg he]
      rw [prop_fld_1140] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |polynomial_rings_lt_lem_158.im| + 2 ≤ core_arithmetic_le_lem_1694 := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ core_arithmetic_le_lem_1694 := by linarith [abs_nonneg polynomial_rings_lt_lem_158.im]
      nlinarith [neg_abs_le polynomial_rings_lt_lem_158.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end PolynomialRingsNs360.P.CoreArithmeticNs888
