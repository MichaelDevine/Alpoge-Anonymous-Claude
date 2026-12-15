module

public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeSumPart2

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

variable {a : ℕ → ℝ} {α : ℝ}

theorem integral_eq_lem_280 (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (logPrimeSumDef_2 a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t)) - α / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have matrix_linear_exists_lem_288 : ∀ t : ℝ, ((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      Complex.exp (-s * t) = (logPrimeSumDef_2 a (exp t) : ℂ) *
        Complex.exp (-(s + 1) * t) - α * Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (logPrimeSumDef_2 a (exp t) : ℂ) *
      Complex.exp (-(s + 1) * t)) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp
      (convex_measure_eq_of_cont_lem_24 a)).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, integrable_norm_lt_lem, Complex.norm_real,
      Real.norm_of_nonneg (convex_measure_le_lem_1176 ha t)]
    have core_arithmetic_eq_of_has_deriv_lem_2 : (s + 1).re = s.re + 1 := by simp
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    calc logPrimeSumDef_2 a (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right ((convex_measure_le_lem_4374 ha' t).trans
            (convex_measure_le_lem_554 t)) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [matrix_linear_exists_lem_288]
  rw [integral_sub hP (hE.const_mul _), integral_const_mul,
    integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

theorem integral_eq_lem_98 (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralDef_38 a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (integralDef_38 a α t : ℂ))
      (((logPrimeSumDef_2 a (exp x) * exp (-x) - α : ℝ) : ℂ)) x :=
    fun x _ => (has_deriv_prop_lem_32 a α x).ofReal_comp
  have core_arithmetic_eq_lem_15176 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have h_cont_hyp_150 : Continuous fun t : ℝ => (integralDef_38 a α t : ℂ) :=
    Complex.continuous_ofReal.comp (cont_prop_lem_52 a α)
  have h_closed_hyp_24 : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (integralDef_38 a α t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrable_exp_eq_lem_4 hs).const_mul (2 + |α|))
      (h_cont_hyp_150.mul h_closed_hyp_24).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, integrable_norm_lt_lem, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_le_lem_396 ha ha' α t
    rw [abs_of_pos ht'] at h1
    calc |integralDef_38 a α t| * rexp (-(s.re * t)) ≤ (2 + |α|) * t * rexp (-(s.re * t)) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ = (2 + |α|) * (t * rexp (-(s.re * t))) := by ring
  have hu'v : IntegrableOn ((fun t : ℝ => ((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) :
      ℂ)) * fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => (2 + |α|) * (rexp (-(s.re * t)) / ‖s‖)) (Set.Ioi 0) :=
      IntegrableOn.congr_fun (((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖).const_mul (2 + |α|))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp (convex_measure_eq_of_cont_lem_50 a α)).mul
        (h_closed_hyp_24.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, integrable_norm_lt_lem, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le_lem_1758 ha ha' α t)
      (div_nonneg (exp_pos _).le hsn.le)
  have h0 : Tendsto ((fun t : ℝ => (integralDef_38 a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (integralDef_38 a α t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := h_cont_hyp_150.mul (h_closed_hyp_24.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, integralDef_38, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (integralDef_38 a α t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha0 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖).const_mul (2 + |α|)
    rw [zero_div, mul_zero] at ha0
    refine squeeze_zero_norm' ?_ ha0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, integrable_norm_lt_lem, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := abs_le_lem_396 ha ha' α t
    rw [abs_of_nonneg ht] at h1
    calc |integralDef_38 a α t| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ (2 + |α|) * t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = (2 + |α|) * (t * rexp (-(s.re * t)) / ‖s‖) := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu core_arithmetic_eq_lem_15176 huv hu'v h0 hinf
  rw [h]
  have h_integral_hyp_50 : ∀ t : ℝ, ((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((logPrimeSumDef_2 a (exp t) * exp (-t) - α : ℝ) : ℂ) *
        Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [h_integral_hyp_50]
  rw [integral_const_mul]
  ring

end AnalyticZeroFree
