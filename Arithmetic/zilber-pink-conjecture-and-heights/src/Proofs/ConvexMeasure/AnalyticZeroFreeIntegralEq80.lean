module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart5

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

theorem integral_eq_lem_80 {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, hasDerivDef T v * (v + integralDef_6 v) =
      convexMeasureDef_586 T + 4 * T + ∫ u in Ioi (0 : ℝ), hasDerivDef 0 u * u := by
  have val_fld_2864 : 0 ≤ T := ht.trans hT
  have hD := cont_abs_le_lem
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v core_arithmetic_eq_lem_15176 => by simp [convex_measure_eq_zero_lem_918 (not_lt.1 core_arithmetic_eq_lem_15176.2)])]
  have hs := integral_eq_lem_180
    (fun u => hasDerivDef T (u + T) * ((u + T) + integralDef_6 (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have matrix_linear_exists_lem_288 : ∀ u ∈ Ioi (0 : ℝ), hasDerivDef T (u + T) * ((u + T) + integralDef_6 (u + T)) =
      hasDerivDef 0 u * integralDef_6 (T + u) + T * hasDerivDef 0 u +
        hasDerivDef 0 u * u := by
    intro u _
    rw [convex_measure_eq_lem_5476, add_comm u T]
    ring
  have h_step_hyp_52604 : ∀ u, 0 ≤ u → |integralDef_6 (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := abs_le_lem_378 (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have core_arithmetic_le_lem_4728 : IntegrableOn (fun u => hasDerivDef 0 u * integralDef_6 (T + u)) (Ioi 0) :=
    integrable_eq_of_cont_abs_lem 0 le_rfl (by fun_prop) h_step_hyp_52604
  have core_arithmetic_le_lem_2850 : IntegrableOn (fun u => hasDerivDef 0 u * 1) (Ioi 0) :=
    integrable_eq_of_cont_abs_lem 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have core_arithmetic_le_lem_3670 : IntegrableOn (fun u => hasDerivDef 0 u * u) (Ioi 0) :=
    integrable_eq_of_cont_abs_lem 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have h_integrable_hyp_156 : IntegrableOn (fun u => T * hasDerivDef 0 u) (Ioi 0) := by
    have h := core_arithmetic_le_lem_2850.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi matrix_linear_exists_lem_288, integral_add
    (f := fun u => hasDerivDef 0 u * integralDef_6 (T + u) + T * hasDerivDef 0 u)
    (core_arithmetic_le_lem_4728.add h_integrable_hyp_156) core_arithmetic_le_lem_3670,
    integral_add core_arithmetic_le_lem_4728 h_integrable_hyp_156, integral_const_mul, integrable_integral_lt_lem_2]
  have hS : ∫ u in Ioi (0 : ℝ), hasDerivDef 0 u * integralDef_6 (T + u) =
      convexMeasureDef_586 T := by
    unfold convexMeasureDef_586 IsSumIntegralLePred
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [sum_eq_lem_1218 (le_of_lt hu)]
  rw [hS]
  ring

theorem log_integral_eq_lem_2 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (convexMeasureDef_288 (Real.log x) v - convexMeasureDef_288 (Real.log x') v) * primeSumDef_8 (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (convexMeasureDef_586 (Real.log x') - convexMeasureDef_586 (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_ne_hyp_304 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := cont_abs_le_lem
  have hP := convex_measure_eq_of_cont_lem_4
  have c1 := cont_eq_lem_240 (Real.log x)
  have c2 := cont_eq_lem_240 (Real.log x')
  have hwt := integrable_log_eq_of_cont_lem_2 hx hxx hP convex_measure_le_lem_3380
    convex_measure_le_lem_554
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) *
      (1 + (primeSumDef_8 (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [convexMeasureDef_288]
    ring
  have hb : ∀ v, 0 ≤ v → |v + integralDef_6 v| ≤ 0 + 2 * v :=
    fun v core_arithmetic_eq_lem_15176 => abs_le_lem_1744 core_arithmetic_eq_lem_15176
  have h1 := integrable_eq_of_cont_abs_lem t matrix_linear_exists_lem_1318 (f := fun v => v + integralDef_6 v)
    (by fun_prop) hb
  have h2 := integrable_eq_of_cont_abs_lem t' matrix_linear_exists_lem_1318 (f := fun v => v + integralDef_6 v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (hasDerivDef t v - hasDerivDef t' v) *
      (v + integralDef_6 v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) * (v + integralDef_6 v) := by
    fun_prop
  have witt_subspace_eq_zero_lem_174 : Tendsto (fun v => (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) * (v + integralDef_6 v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [convex_measure_eq_zero_lem_544 le_rfl, convex_measure_eq_zero_lem_544 h_ne_hyp_304] using h
  have hinf : Tendsto (fun v => (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) * (v + integralDef_6 v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v core_arithmetic_eq_lem_15176
    obtain ⟨n0, n1⟩ := convex_measure_le_lem_324 h_ne_hyp_304 v
    have hbv := abs_le_lem_1744 core_arithmetic_eq_lem_15176
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) * |v + integralDef_6 v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have h_exp_eq_hyp_10 := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => convexMeasureDef_466 t v - convexMeasureDef_466 t' v)
    (u' := fun v => hasDerivDef t v - hasDerivDef t' v)
    (v := fun v => v + integralDef_6 v)
    (v' := fun v => 1 + (primeSumDef_8 (rexp v) * rexp (-v) - 1))
    (fun v _ => (has_deriv_eq_lem_78 t v).sub (has_deriv_eq_lem_78 t' v))
    (fun v _ => (hasDerivAt_id' v).add (has_deriv_prop_lem_22 v))
    huv hu'v witt_subspace_eq_zero_lem_174 hinf
  beta_reduce at h_exp_eq_hyp_10
  have hlhs : ∫ v in Ioi t, (convexMeasureDef_288 t v - convexMeasureDef_288 t' v) * primeSumDef_8 (rexp v) =
      ∫ v in Ioi t, (convexMeasureDef_466 t v - convexMeasureDef_466 t' v) *
        (1 + (primeSumDef_8 (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [convexMeasureDef_288]
    ring
  have hsplit : ∫ v in Ioi t, (hasDerivDef t v - hasDerivDef t' v) *
      (v + integralDef_6 v) =
      (∫ v in Ioi t, hasDerivDef t v * (v + integralDef_6 v)) -
        ∫ v in Ioi t, hasDerivDef t' v * (v + integralDef_6 v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, h_exp_eq_hyp_10, hsplit, integral_eq_lem_80 matrix_linear_exists_lem_1318 le_rfl,
    integral_eq_lem_80 matrix_linear_exists_lem_1318 h_ne_hyp_304]
  ring

end AnalyticZeroFree
