module

public import Proofs.ConvexMeasure.ConvexMeasureNs608IntegralLt

@[expose] public section

namespace AnalyticZeroFree.ConvexMeasureNs608

open Real MeasureTheory Filter Topology

theorem integrable_eq_lem_42 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ => (D v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0) := by
  have h_step_hyp_3686 := hD.continuous
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ v : ℝ, (-z * v).re = -z.re * v := fun v => by simp
  refine integrable_prop_of_measurable_norm_lem (A := ‖D 0‖) (B := L) hz L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun v core_arithmetic_eq_lem_15176 => ?_
  rw [norm_mul, Complex.norm_exp, core_arithmetic_eq_of_has_deriv_lem_2, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_lem_120 hD core_arithmetic_eq_lem_15176.le) (Real.exp_pos _).le

theorem integral_eq_lem_390 (r : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    IsIntegralLtPred r D t = ∫ v in Set.Ioi t, rexp (-r * (v - t)) * D v := by
  unfold IsIntegralLtPred
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_add_left_eq_self (μ := volume)
    (fun v => (Set.Ioi t).indicator (fun v => rexp (-r * (v - t)) * D v) v) t)
  congr 1
  ext u
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_right, add_sub_cancel_left]

theorem integrable_eq_lem_24 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D)
    {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (IsIntegralLtPred r D t : ℂ) * Complex.exp (-s * t))
      (Set.Ioi 0) := by
  have hlip : LipschitzOnWith (Real.toNNReal (L / r)) (IsIntegralLtPred r D) (Set.Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => by
      rw [Real.coe_toNNReal _ (div_nonneg L.coe_nonneg hr.le)]
      exact convex_measure_le_lem_4330 hD hr ht ht'
  have hcont : ContinuousOn (fun t : ℝ => (IsIntegralLtPred r D t : ℂ) * Complex.exp (-s * t))
      (Set.Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn hlip.continuousOn).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * t)).continuousOn).mono
      Set.Ioi_subset_Ici_self
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t => by simp
  refine integrable_prop_of_measurable_norm_lem (A := ‖IsIntegralLtPred r D 0‖) (B := L / r) hs
    (div_nonneg L.2 hr.le) (hcont.aestronglyMeasurable measurableSet_Ioi) fun t ht => ?_
  rw [norm_mul, Complex.norm_exp, core_arithmetic_eq_of_has_deriv_lem_2, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := convex_measure_le_lem_4330 hD hr ht.le le_rfl
  rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_pos ht] at h1
  have h2 := norm_sub_norm_le (IsIntegralLtPred r D t) (IsIntegralLtPred r D 0)
  linarith


theorem integral_eq_lem_30 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r : ℝ}
    (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) (hsr : s ≠ r) :
    ∫ t in Set.Ioi (0 : ℝ), (IsIntegralLtPred r D t : ℂ) * Complex.exp (-s * t) =
      ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r : ℂ) * t)) / (r - s) := by
  have h_step_hyp_3686 := hD.continuous
  have hrs : (r : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsr)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t => by simp
  let f : ℝ → ℝ → ℂ := fun t v =>
    if t < v then ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t) else 0
  have hA : ∀ t ∈ Set.Ioi (0 : ℝ),
      (IsIntegralLtPred r D t : ℂ) * Complex.exp (-s * t) = ∫ v in Set.Ioi (0 : ℝ), f t v := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hf : ∀ v, f t v = (Set.Ioi t).indicator
        (fun v => ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t)) v := fun v => by
      simp only [f, Set.indicator_apply, Set.mem_Ioi]
    rw [integral_eq_lem_390, ← integral_complex_ofReal, ← integral_mul_const]
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 ht'.le]
  set m := min r s.re with h_eq_hyp_2040
  have hm : 0 < m := lt_min hr hs
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hg1 : IntegrableOn (fun t : ℝ => rexp (-(m / 2) * t)) (Set.Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 (half_pos hm)
    have hg2 : IntegrableOn (fun v : ℝ => (‖D 0‖ + L * v) * rexp (-(m / 2) * v)) (Set.Ioi 0) :=
      integrable_prop_of_measurable_norm_lem (A := ‖D 0‖) (B := L) (half_pos hm) L.2
        (Continuous.aestronglyMeasurable (by fun_prop)) fun v core_arithmetic_eq_lem_15176 => by
          rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _)
            (mul_nonneg L.coe_nonneg core_arithmetic_eq_lem_15176.le)) (Real.exp_pos _).le)]
    refine Integrable.mono' (hg1.mul_prod hg2) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      show Measurable fun p : ℝ × ℝ => if p.1 < p.2 then
        ((rexp (-r * (p.2 - p.1)) * D p.2 : ℝ) : ℂ) * Complex.exp (-s * p.1) else 0
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (Continuous.measurable (by fun_prop)) measurable_const
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := hp
      have h_step_hyp_40202 : (0 : ℝ) < p.1 := hp1
      have h_lt_hyp_1748 : (0 : ℝ) < p.2 := hp2
      have hnn : 0 ≤ rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (add_nonneg (norm_nonneg _)
          (mul_nonneg L.coe_nonneg h_lt_hyp_1748.le)) (Real.exp_pos _).le)
      show ‖f p.1 p.2‖ ≤ _
      simp only [f]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp, core_arithmetic_eq_of_has_deriv_lem_2]
        have h_step_hyp_43102 := norm_le_lem_120 hD h_lt_hyp_1748.le
        have matrix_linear_eq_lem_5150 : rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1) ≤
            rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have h1 : m * (p.2 - p.1) ≤ r * (p.2 - p.1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
          have h2 : m * p.1 ≤ s.re * p.1 := mul_le_mul_of_nonneg_right (min_le_right _ _) h_step_hyp_40202.le
          have h3 : 0 ≤ m * (p.2 - p.1) := mul_nonneg hm.le (by linarith)
          linarith
        calc rexp (-r * (p.2 - p.1)) * ‖D p.2‖ * rexp (-s.re * p.1)
            = (rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1)) * ‖D p.2‖ := by ring
          _ ≤ (rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2)) * (‖D 0‖ + L * p.2) :=
            mul_le_mul matrix_linear_eq_lem_5150 h_step_hyp_43102 (norm_nonneg _) (by positivity)
          _ = rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) := by ring
      · rw [norm_zero]
        exact hnn
  have hC : ∀ v ∈ Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f t v =
      ((rexp (-r * v) * D v : ℝ) : ℂ) * ((Complex.exp ((r - s) * v) - 1) / (r - s)) := by
    intro v core_arithmetic_eq_lem_15176
    have hv' : (0 : ℝ) < v := core_arithmetic_eq_lem_15176
    have hf : ∀ t, f t v = (Set.Iio v).indicator
        (fun t => ((rexp (-r * v) * D v : ℝ) : ℂ) * Complex.exp ((r - s) * t)) t := fun t => by
      simp only [f, Set.indicator_apply, Set.mem_Iio]
      split_ifs
      · push_cast
        have e1 : Complex.exp (-(r : ℂ) * (v - t)) * Complex.exp (-s * t) =
            Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * t) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          ring_nf
        linear_combination (D v : ℂ) * e1
      · rfl
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv'.le,
      integral_exp_mul_complex hrs]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hA, integral_integral_swap hint,
    setIntegral_congr_fun measurableSet_Ioi hC]
  have hD1 := integrable_eq_lem_42 hD hs
  have val_fld_5152 := integrable_eq_lem_42 hD (z := (r : ℂ)) (by simpa using hr)
  rw [← integral_sub hD1 val_fld_5152, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  push_cast
  have e2 : Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * v) = Complex.exp (-s * v) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [← e2]
  ring

end AnalyticZeroFree.ConvexMeasureNs608
