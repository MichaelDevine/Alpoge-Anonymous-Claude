module

public import Proofs.Measure.MeasureIntegralPrime9
public import Proofs.Measure.MeasureIntegrableIntegralEq54

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology

theorem deriv_exp_lem_2 (t : ℝ) :
    HasDerivAt integralExpDef_2 (primeLogFinsetDef_12 (exp t) * exp (-t) - 1) t :=
  (continuous_exp_lem_4.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_lem_64 : Continuous integralExpDef_2 :=
  continuous_iff_continuousAt.2 fun t => (deriv_exp_lem_2 t).continuousAt

theorem aux_le_lem_1694 (t : ℝ) : |integralExpDef_2 t| ≤ |t| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 1)
    (f := fun u : ℝ => primeLogFinsetDef_12 (exp u) * exp (-u) - 1)
    fun u _ => by rw [Real.norm_eq_abs]; exact exp_le_lem_139 u
  simpa [integralExpDef_2, Real.norm_eq_abs] using h

theorem integral_complex_lem_11 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integralExpDef_2 t : ℂ) * Complex.exp (-s * t) =
      1 / s * ∫ t in Set.Ioi (0 : ℝ),
        ((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (integralExpDef_2 t : ℂ))
      (((primeLogFinsetDef_12 (exp x) * exp (-x) - 1 : ℝ) : ℂ)) x :=
    fun x _ => (deriv_exp_lem_2 x).ofReal_comp
  have aux_sym_6589 : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
      (Complex.exp (-s * x)) x := by
    intro x _
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp.neg).div_const s
    have h' := h.comp_ofReal
    convert h' using 1
    · funext y
      simp only [Pi.neg_apply, id]
    · simp only [id]
      field_simp
  have h_step_32086 : Continuous fun t : ℝ => (integralExpDef_2 t : ℂ) :=
    Complex.continuous_ofReal.comp continuous_lem_64
  have h_step_7328 : Continuous fun t : ℝ => Complex.exp (-s * t) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have huv : IntegrableOn ((fun t : ℝ => (integralExpDef_2 t : ℂ)) *
      fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) := by
    refine Integrable.mono' (integrable_lem_38 hs) (h_step_32086.mul h_step_7328).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [Pi.mul_apply, norm_mul, complex_norm_eq_lem_8, Complex.norm_real, Real.norm_eq_abs]
    have h1 := aux_le_lem_1694 t
    rw [abs_of_pos ht'] at h1
    exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  have hu'v : IntegrableOn ((fun t : ℝ => ((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => rexp (-(s.re * t)) / ‖s‖) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).div_const ‖s‖)
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb
      (((Complex.continuous_ofReal.comp continuous_exp_lem_4).mul
        (h_step_7328.neg.div_const s))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, complex_norm_eq_lem_8, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := exp_le_lem_139 t
    calc |primeLogFinsetDef_12 (exp t) * exp (-t) - 1| * (rexp (-(s.re * t)) / ‖s‖)
        ≤ 1 * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = rexp (-(s.re * t)) / ‖s‖ := one_mul _
  have h0 : Tendsto ((fun t : ℝ => (integralExpDef_2 t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ((fun t : ℝ => (integralExpDef_2 t : ℂ)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := h_step_32086.mul (h_step_7328.neg.div_const s)
    have h := hc.tendsto 0
    simp only [Pi.mul_apply, integralExpDef_2, intervalIntegral.integral_same,
      Complex.ofReal_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto ((fun t : ℝ => (integralExpDef_2 t : ℂ)) *
      fun t : ℝ => -Complex.exp (-s * t) / s) atTop (𝓝 0) := by
    have ha := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs).div_const ‖s‖
    rw [zero_div] at ha
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Pi.mul_apply, norm_mul, norm_div, norm_neg, complex_norm_eq_lem_8, Complex.norm_real,
      Real.norm_eq_abs, rpow_one, neg_mul]
    have h1 := aux_le_lem_1694 t
    rw [abs_of_nonneg ht] at h1
    calc |integralExpDef_2 t| * (rexp (-(s.re * t)) / ‖s‖) ≤ t * (rexp (-(s.re * t)) / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (exp_pos _).le hsn.le)
      _ = t * rexp (-(s.re * t)) / ‖s‖ := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu aux_sym_6589 huv hu'v h0 hinf
  rw [h]
  have h_step_54194 : ∀ t : ℝ, ((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
      (-Complex.exp (-s * t) / s) =
      -(1 / s) * (((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t)) :=
    fun t => by ring
  simp_rw [h_step_54194]
  rw [integral_const_mul]
  ring

theorem integral_complex_lem_21 {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ) *
        Complex.exp (-s * t) =
      (∫ t in Set.Ioi (0 : ℝ), (primeLogFinsetDef_12 (exp t) : ℂ) * Complex.exp (-(s + 1) * t)) - 1 / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have aux_sym_2202 : ∀ t : ℝ, ((primeLogFinsetDef_12 (exp t) * exp (-t) - 1 : ℝ) : ℂ) * Complex.exp (-s * t) =
      (primeLogFinsetDef_12 (exp t) : ℂ) * Complex.exp (-(s + 1) * t) - Complex.exp (-s * t) := by
    intro t
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_one]
    rw [show -(s + 1) * (t : ℂ) = -(t : ℂ) + -s * t by ring, Complex.exp_add]
    ring
  have hE : IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hs) 0
  have hP : IntegrableOn (fun t : ℝ => (primeLogFinsetDef_12 (exp t) : ℂ) * Complex.exp (-(s + 1) * t))
      (Set.Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ => log 4 * rexp (-(s.re * t))) (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 hs).const_mul (log 4))
        (fun t _ => by simp only [neg_mul]) measurableSet_Ioi
    refine Integrable.mono' hb ((Complex.continuous_ofReal.comp continuous_exp_lem_2).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        Complex.continuous_ofReal))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, complex_norm_eq_lem_8, Complex.norm_real,
      Real.norm_of_nonneg (exp_le_lem_277 t)]
    have aux_sym_8919 : (s + 1).re = s.re + 1 := by simp
    rw [aux_sym_8919]
    calc primeLogFinsetDef_12 (exp t) * rexp (-((s.re + 1) * t))
        ≤ log 4 * exp t * rexp (-((s.re + 1) * t)) :=
          mul_le_mul_of_nonneg_right (exp_log_le_lem_16 t) (exp_pos _).le
      _ = log 4 * rexp (-(s.re * t)) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
  simp_rw [aux_sym_2202]
  rw [integral_sub hP hE, integral_exp_mul_complex_Ioi (by simpa using hs) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

end aux_sym_9833
