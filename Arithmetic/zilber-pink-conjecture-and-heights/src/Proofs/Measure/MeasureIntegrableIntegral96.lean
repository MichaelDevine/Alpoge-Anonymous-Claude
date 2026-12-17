module

public import Proofs.Measure.MeasureIntegrableIntegralEq38

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

theorem integral_lem_6 {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, auxDef_2605 T v * (v + integralExpDef_2 v) =
      auxDef_9133 T + 4 * T + ∫ u in Ioi (0 : ℝ), auxDef_2605 0 u * u := by
  have aux_sym_4786 : 0 ≤ T := ht.trans hT
  have hD := continuous_lem_64
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v aux_sym_6589 => by simp [aux_eq_zero_lem_1752 (not_lt.1 aux_sym_6589.2)])]
  have hs := integral_eq_lem_48
    (fun u => auxDef_2605 T (u + T) * ((u + T) + integralExpDef_2 (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have aux_sym_2202 : ∀ u ∈ Ioi (0 : ℝ), auxDef_2605 T (u + T) * ((u + T) + integralExpDef_2 (u + T)) =
      auxDef_2605 0 u * integralExpDef_2 (T + u) + T * auxDef_2605 0 u +
        auxDef_2605 0 u * u := by
    intro u _
    rw [aux_eq_lem_12060, add_comm u T]
    ring
  have h_step_46571 : ∀ u, 0 ≤ u → |integralExpDef_2 (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := aux_le_lem_1694 (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have aux_sym_7635 : IntegrableOn (fun u => auxDef_2605 0 u * integralExpDef_2 (T + u)) (Ioi 0) :=
    integrable_of_continuous_lem 0 le_rfl (by fun_prop) h_step_46571
  have aux_sym_4725 : IntegrableOn (fun u => auxDef_2605 0 u * 1) (Ioi 0) :=
    integrable_of_continuous_lem 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have aux_sym_5959 : IntegrableOn (fun u => auxDef_2605 0 u * u) (Ioi 0) :=
    integrable_of_continuous_lem 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have h_step_48197 : IntegrableOn (fun u => T * auxDef_2605 0 u) (Ioi 0) := by
    have h := aux_sym_4725.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi aux_sym_2202, integral_add
    (f := fun u => auxDef_2605 0 u * integralExpDef_2 (T + u) + T * auxDef_2605 0 u)
    (aux_sym_7635.add h_step_48197) aux_sym_5959,
    integral_add aux_sym_7635 h_step_48197, integral_const_mul, integral_eq_lem_73]
  have hS : ∫ u in Ioi (0 : ℝ), auxDef_2605 0 u * integralExpDef_2 (T + u) =
      auxDef_9133 T := by
    unfold auxDef_9133 integralSumDef
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [sum_lem_115 (le_of_lt hu)]
  rw [hS]
  ring

theorem integral_log_lem_2 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (auxDef_4552 (Real.log x) v - auxDef_4552 (Real.log x') v) * primeLogFinsetDef_12 (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (auxDef_9133 (Real.log x') - auxDef_9133 (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have aux_sym_9449 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_36891 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := continuous_lem_64
  have hP := continuous_exp_lem_2
  have c1 := continuous_lem_142 (Real.log x)
  have c2 := continuous_lem_142 (Real.log x')
  have hwt := integrable_log_of_continuous_lem_2 hx hxx hP exp_le_lem_277
    exp_log_le_lem_16
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (auxDef_7455 t v - auxDef_7455 t' v) *
      (1 + (primeLogFinsetDef_12 (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [auxDef_4552]
    ring
  have hb : ∀ v, 0 ≤ v → |v + integralExpDef_2 v| ≤ 0 + 2 * v :=
    fun v aux_sym_6589 => aux_le_lem_7663 aux_sym_6589
  have h1 := integrable_of_continuous_lem t aux_sym_9449 (f := fun v => v + integralExpDef_2 v)
    (by fun_prop) hb
  have h2 := integrable_of_continuous_lem t' aux_sym_9449 (f := fun v => v + integralExpDef_2 v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (auxDef_2605 t v - auxDef_2605 t' v) *
      (v + integralExpDef_2 v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (auxDef_7455 t v - auxDef_7455 t' v) * (v + integralExpDef_2 v) := by
    fun_prop
  have aux_sym_6647 : Tendsto (fun v => (auxDef_7455 t v - auxDef_7455 t' v) * (v + integralExpDef_2 v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [aux_eq_zero_lem_1014 le_rfl, aux_eq_zero_lem_1014 h_step_36891] using h
  have hinf : Tendsto (fun v => (auxDef_7455 t v - auxDef_7455 t' v) * (v + integralExpDef_2 v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v aux_sym_6589
    obtain ⟨n0, n1⟩ := aux_le_lem_746 h_step_36891 v
    have hbv := aux_le_lem_7663 aux_sym_6589
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (auxDef_7455 t v - auxDef_7455 t' v) * |v + integralExpDef_2 v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have h_step_21121 := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => auxDef_7455 t v - auxDef_7455 t' v)
    (u' := fun v => auxDef_2605 t v - auxDef_2605 t' v)
    (v := fun v => v + integralExpDef_2 v)
    (v' := fun v => 1 + (primeLogFinsetDef_12 (rexp v) * rexp (-v) - 1))
    (fun v _ => (deriv_lem_26 t v).sub (deriv_lem_26 t' v))
    (fun v _ => (hasDerivAt_id' v).add (deriv_exp_lem_2 v))
    huv hu'v aux_sym_6647 hinf
  beta_reduce at h_step_21121
  have hlhs : ∫ v in Ioi t, (auxDef_4552 t v - auxDef_4552 t' v) * primeLogFinsetDef_12 (rexp v) =
      ∫ v in Ioi t, (auxDef_7455 t v - auxDef_7455 t' v) *
        (1 + (primeLogFinsetDef_12 (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [auxDef_4552]
    ring
  have hsplit : ∫ v in Ioi t, (auxDef_2605 t v - auxDef_2605 t' v) *
      (v + integralExpDef_2 v) =
      (∫ v in Ioi t, auxDef_2605 t v * (v + integralExpDef_2 v)) -
        ∫ v in Ioi t, auxDef_2605 t' v * (v + integralExpDef_2 v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, h_step_21121, hsplit, integral_lem_6 aux_sym_9449 le_rfl,
    integral_lem_6 aux_sym_9449 h_step_36891]
  ring

end aux_sym_9833
