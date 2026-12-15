module

public import Proofs.ConvexMeasure.ConvexMeasureNs608IntegrableEq42

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology ConvexMeasureNs608

noncomputable def IsSumIntegralLePred {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem convex_measure_eq_lem_6486 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsSumIntegralLePred a r D t = IsSumIntegralLePred a r (fun v => D (max v 0)) t := by
  unfold IsSumIntegralLePred
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem sum_eq_lem_96 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    IsSumIntegralLePred a r D t = ∑ k, a k * IsIntegralLtPred (r k) D t := by
  unfold IsSumIntegralLePred IsIntegralLtPred
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrable_eq_lem_62 hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem convex_measure_prop_lem_1766 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (IsSumIntegralLePred a r D) (Set.Ici 0) := by
  have hL := convex_measure_eq_lem_4618 hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, convex_measure_eq_lem_6486 a r D ht, convex_measure_eq_lem_6486 a r D ht',
    sum_eq_lem_96 hr hL ht, sum_eq_lem_96 hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact convex_measure_le_lem_4330 hL (hr k) ht ht'

theorem tendsto_sum_prop_lem_2 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (IsSumIntegralLePred a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := convex_measure_eq_lem_4618 hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v core_arithmetic_eq_lem_15176 => by simp only [max_eq_left core_arithmetic_eq_lem_15176])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_prop_lem_40 hL (hr k) hc').const_mul (a k)
  have zmodDef_48 : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [zmodDef_48]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [convex_measure_eq_lem_6486 a r D ht, sum_eq_lem_96 hr hL ht]

theorem sum_integral_eq_lem_2 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (IsSumIntegralLePred a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := convex_measure_eq_lem_4618 hD
  have h_step_hyp_47186 : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have matrix_linear_exists_lem_288 : ∀ t ∈ Set.Ioi (0 : ℝ), (IsSumIntegralLePred a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((IsIntegralLtPred (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [convex_measure_eq_lem_6486 a r D ht'.le, sum_eq_lem_96 hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi matrix_linear_exists_lem_288, integral_finsetSum _ fun k _ =>
    (integrable_eq_lem_24 hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_eq_lem_30 hL (hr k) hs (hsr k), h_step_hyp_47186 s, h_step_hyp_47186 (r k)]
  ring

end AnalyticZeroFree
