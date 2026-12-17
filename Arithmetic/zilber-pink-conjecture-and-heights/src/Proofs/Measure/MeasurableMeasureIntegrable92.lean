module

public import Proofs.Measure.MeasureIntegrableIntegral80

@[expose] public section

namespace aux_sym_9833.AuxNs1989

open Real MeasureTheory Filter Topology

theorem integrable_complex_of_nnreal_lem_2 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun v : ℝ => (D v : ℂ) * Complex.exp (-z * v)) (Set.Ioi 0) := by
  have h_step_3241 := hD.continuous
  have aux_sym_8919 : ∀ v : ℝ, (-z * v).re = -z.re * v := fun v => by simp
  refine integrable_of_measurable_measure_lem_2 (A := ‖D 0‖) (B := L) hz L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun v aux_sym_6589 => ?_
  rw [norm_mul, Complex.norm_exp, aux_sym_8919, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_of_nnreal_lem hD aux_sym_6589.le) (Real.exp_pos _).le

theorem integral_eq_lem_101 (r : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    integralDef_13 r D t = ∫ v in Set.Ioi t, rexp (-r * (v - t)) * D v := by
  unfold integralDef_13
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine Eq.trans ?_ (integral_add_left_eq_self (μ := volume)
    (fun v => (Set.Ioi t).indicator (fun v => rexp (-r * (v - t)) * D v) v) t)
  congr 1
  ext u
  simp only [Set.indicator_apply, Set.mem_Ioi, lt_add_iff_pos_right, add_sub_cancel_left]

theorem integrable_complex_of_nnreal_lem {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D)
    {r : ℝ} (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (integralDef_13 r D t : ℂ) * Complex.exp (-s * t))
      (Set.Ioi 0) := by
  have hlip : LipschitzOnWith (Real.toNNReal (L / r)) (integralDef_13 r D) (Set.Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => by
      rw [Real.coe_toNNReal _ (div_nonneg L.coe_nonneg hr.le)]
      exact dist_le_of_nnreal_lem_83 hD hr ht ht'
  have hcont : ContinuousOn (fun t : ℝ => (integralDef_13 r D t : ℂ) * Complex.exp (-s * t))
      (Set.Ioi 0) :=
    ((Complex.continuous_ofReal.comp_continuousOn hlip.continuousOn).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * t)).continuousOn).mono
      Set.Ioi_subset_Ici_self
  have aux_sym_8919 : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t => by simp
  refine integrable_of_measurable_measure_lem_2 (A := ‖integralDef_13 r D 0‖) (B := L / r) hs
    (div_nonneg L.2 hr.le) (hcont.aestronglyMeasurable measurableSet_Ioi) fun t ht => ?_
  rw [norm_mul, Complex.norm_exp, aux_sym_8919, Complex.norm_real]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 := dist_le_of_nnreal_lem_83 hD hr ht.le le_rfl
  rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_pos ht] at h1
  have h2 := norm_sub_norm_le (integralDef_13 r D t) (integralDef_13 r D 0)
  linarith


theorem integral_complex_of_nnreal_lem {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r : ℝ}
    (hr : 0 < r) {s : ℂ} (hs : 0 < s.re) (hsr : s ≠ r) :
    ∫ t in Set.Ioi (0 : ℝ), (integralDef_13 r D t : ℂ) * Complex.exp (-s * t) =
      ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r : ℂ) * t)) / (r - s) := by
  have h_step_3241 := hD.continuous
  have hrs : (r : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsr)
  have aux_sym_8919 : ∀ t : ℝ, (-s * t).re = -s.re * t := fun t => by simp
  let f : ℝ → ℝ → ℂ := fun t v =>
    if t < v then ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t) else 0
  have hA : ∀ t ∈ Set.Ioi (0 : ℝ),
      (integralDef_13 r D t : ℂ) * Complex.exp (-s * t) = ∫ v in Set.Ioi (0 : ℝ), f t v := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hf : ∀ v, f t v = (Set.Ioi t).indicator
        (fun v => ((rexp (-r * (v - t)) * D v : ℝ) : ℂ) * Complex.exp (-s * t)) v := fun v => by
      simp only [f, Set.indicator_apply, Set.mem_Ioi]
    rw [integral_eq_lem_101, ← integral_complex_ofReal, ← integral_mul_const]
    simp_rw [hf]
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_right.2 ht'.le]
  set m := min r s.re with h_step_11530
  have hm : 0 < m := lt_min hr hs
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hg1 : IntegrableOn (fun t : ℝ => rexp (-(m / 2) * t)) (Set.Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 (half_pos hm)
    have hg2 : IntegrableOn (fun v : ℝ => (‖D 0‖ + L * v) * rexp (-(m / 2) * v)) (Set.Ioi 0) :=
      integrable_of_measurable_measure_lem_2 (A := ‖D 0‖) (B := L) (half_pos hm) L.2
        (Continuous.aestronglyMeasurable (by fun_prop)) fun v aux_sym_6589 => by
          rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _)
            (mul_nonneg L.coe_nonneg aux_sym_6589.le)) (Real.exp_pos _).le)]
    refine Integrable.mono' (hg1.mul_prod hg2) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      show Measurable fun p : ℝ × ℝ => if p.1 < p.2 then
        ((rexp (-r * (p.2 - p.1)) * D p.2 : ℝ) : ℂ) * Complex.exp (-s * p.1) else 0
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        (Continuous.measurable (by fun_prop)) measurable_const
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
      refine Eventually.of_forall fun p hp => ?_
      obtain ⟨hp1, hp2⟩ := hp
      have h_step_35488 : (0 : ℝ) < p.1 := hp1
      have h_step_41975 : (0 : ℝ) < p.2 := hp2
      have hnn : 0 ≤ rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (add_nonneg (norm_nonneg _)
          (mul_nonneg L.coe_nonneg h_step_41975.le)) (Real.exp_pos _).le)
      show ‖f p.1 p.2‖ ≤ _
      simp only [f]
      split_ifs with h
      · rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_exp, aux_sym_8919]
        have h_step_38058 := norm_le_of_nnreal_lem hD h_step_41975.le
        have aux_sym_4200 : rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1) ≤
            rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2) := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have h1 : m * (p.2 - p.1) ≤ r * (p.2 - p.1) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
          have h2 : m * p.1 ≤ s.re * p.1 := mul_le_mul_of_nonneg_right (min_le_right _ _) h_step_35488.le
          have h3 : 0 ≤ m * (p.2 - p.1) := mul_nonneg hm.le (by linarith)
          linarith
        calc rexp (-r * (p.2 - p.1)) * ‖D p.2‖ * rexp (-s.re * p.1)
            = (rexp (-r * (p.2 - p.1)) * rexp (-s.re * p.1)) * ‖D p.2‖ := by ring
          _ ≤ (rexp (-(m / 2) * p.1) * rexp (-(m / 2) * p.2)) * (‖D 0‖ + L * p.2) :=
            mul_le_mul aux_sym_4200 h_step_38058 (norm_nonneg _) (by positivity)
          _ = rexp (-(m / 2) * p.1) * ((‖D 0‖ + L * p.2) * rexp (-(m / 2) * p.2)) := by ring
      · rw [norm_zero]
        exact hnn
  have hC : ∀ v ∈ Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f t v =
      ((rexp (-r * v) * D v : ℝ) : ℂ) * ((Complex.exp ((r - s) * v) - 1) / (r - s)) := by
    intro v aux_sym_6589
    have hv' : (0 : ℝ) < v := aux_sym_6589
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
  have hD1 := integrable_complex_of_nnreal_lem_2 hD hs
  have aux_sym_8433 := integrable_complex_of_nnreal_lem_2 hD (z := (r : ℂ)) (by simpa using hr)
  rw [← integral_sub hD1 aux_sym_8433, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  push_cast
  have e2 : Complex.exp (-(r : ℂ) * v) * Complex.exp ((r - s) * v) = Complex.exp (-s * v) := by
    rw [← Complex.exp_add]
    ring_nf
  rw [← e2]
  ring

end aux_sym_9833.AuxNs1989
