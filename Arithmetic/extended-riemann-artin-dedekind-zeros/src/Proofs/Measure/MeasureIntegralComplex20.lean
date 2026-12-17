module

public import Proofs.Measure.MeasurableMeasureIntegrable92

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology AuxNs1989

noncomputable def integralSumDef {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem aux_eq_lem_14043 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    integralSumDef a r D t = integralSumDef a r (fun v => D (max v 0)) t := by
  unfold integralSumDef
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem sum_eq_of_nnreal_lem {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    integralSumDef a r D t = ∑ k, a k * integralDef_13 (r k) D t := by
  unfold integralSumDef integralDef_13
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (integrable_of_nnreal_lem hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem nnreal_exists_lem_9 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (integralSumDef a r D) (Set.Ici 0) := by
  have hL := of_nnreal_lem_311 hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, aux_eq_lem_14043 a r D ht, aux_eq_lem_14043 a r D ht',
    sum_eq_of_nnreal_lem hr hL ht, sum_eq_of_nnreal_lem hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact dist_le_of_nnreal_lem_83 hL (hr k) ht ht'

theorem tendsto_nhds_of_nnreal_lem_7 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (integralSumDef a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := of_nnreal_lem_311 hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v aux_sym_6589 => by simp only [max_eq_left aux_sym_6589])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_nhds_of_nnreal_lem_12 hL (hr k) hc').const_mul (a k)
  have aux_sym_1515 : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [aux_sym_1515]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [aux_eq_lem_14043 a r D ht, sum_eq_of_nnreal_lem hr hL ht]

theorem integral_complex_of_nnreal_lem_2 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (integralSumDef a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := of_nnreal_lem_311 hD
  have h_step_41706 : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have aux_sym_2202 : ∀ t ∈ Set.Ioi (0 : ℝ), (integralSumDef a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((integralDef_13 (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [aux_eq_lem_14043 a r D ht'.le, sum_eq_of_nnreal_lem hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi aux_sym_2202, integral_finsetSum _ fun k _ =>
    (integrable_complex_of_nnreal_lem hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_complex_of_nnreal_lem hL (hr k) hs (hsr k), h_step_41706 s, h_step_41706 (r k)]
  ring

end aux_sym_9833
