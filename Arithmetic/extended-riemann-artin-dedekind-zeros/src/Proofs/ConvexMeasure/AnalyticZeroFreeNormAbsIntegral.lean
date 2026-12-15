module

public import Proofs.ConvexMeasure.AnalyticZeroFreeContEq222

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

variable {G : ℝ → ℝ} {L : NNReal} {F : ℂ → ℂ}

noncomputable def IsNormAbsIntegralLePred : ℝ := ∫ u : ℝ, |u| * ‖convexMeasureDef_298 u‖

theorem measurable_le_lem_4 : 0 ≤ IsNormAbsIntegralLePred :=
  integral_nonneg (fun u => by positivity)

theorem measurable_eq_lem_222 (hG : LipschitzOnWith L G (Set.Ici 0))
    (σ T : ℝ) : AEStronglyMeasurable (fun u : ℝ => IsIntegrableLtPred G σ (T - u)) volume := by
  have he : (fun u : ℝ => IsIntegrableLtPred G σ (T - u)) = Set.indicator (Set.Iio T)
      (fun u : ℝ => (G (T - u) : ℂ) * Complex.exp (-(σ : ℂ) * ((T - u : ℝ) : ℂ))) := by
    funext u
    simp only [IsIntegrableLtPred, Set.indicator, Set.mem_Ioi, Set.mem_Iio, sub_pos]
  rw [he, aestronglyMeasurable_indicator_iff measurableSet_Iio]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Iio
  have hc : ContinuousOn (fun u : ℝ => G (T - u)) (Set.Iio T) :=
    hG.continuousOn.comp (by fun_prop) (fun u hu => by
      simp only [Set.mem_Ici, sub_nonneg]
      exact le_of_lt hu)
  exact (Complex.continuous_ofReal.comp_continuousOn hc).mul (by fun_prop)

theorem integrable_eq_lem_224 (hG : LipschitzOnWith L G (Set.Ici 0))
    (T : ℝ) : Integrable (fun u : ℝ => IsIntegrableLtPred G 0 (T - u) * convexMeasureDef_298 u) := by
  refine ((integrable_eq_lem_158.norm.const_mul (|G 0| + L * |T|)).add
    (integrable_norm_abs_eq_lem.const_mul (L : ℝ))).mono'
    ((measurable_eq_lem_222 hG 0 T).mul
      integrable_eq_lem_158.aestronglyMeasurable) (Eventually.of_forall (fun u => ?_))
  rw [norm_mul]
  have h1 := norm_abs_le_lem_146 hG le_rfl (T - u)
  have h2 : |T - u| ≤ |T| + |u| := abs_sub _ _
  have h3 : 0 ≤ ‖convexMeasureDef_298 u‖ := norm_nonneg _
  have h4 : (0 : ℝ) ≤ L := L.coe_nonneg
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

theorem norm_abs_integral_le_lem (hG : LipschitzOnWith L G (Set.Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) :
    ‖(G T : ℂ) - ∫ u : ℝ, IsIntegrableLtPred G 0 (T - u) * convexMeasureDef_298 u‖ ≤
      L * IsNormAbsIntegralLePred + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖ := by
  have hk := integrable_eq_lem_158
  have hg0 := integrable_eq_lem_224 hG T
  have h_step_hyp_14776 : (G T : ℂ) = ∫ u : ℝ, (G T : ℂ) * convexMeasureDef_298 u := by
    rw [integral_const_mul, integrable_eq_of_integral_lem, mul_one]
  have hb : Integrable (fun u : ℝ => (L : ℝ) * (|u| * ‖convexMeasureDef_298 u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖convexMeasureDef_298 u‖) u) :=
    (integrable_norm_abs_eq_lem.const_mul _).add
      ((hk.norm.indicator measurableSet_Ici).const_mul _)
  have zmodDef_48 : ∫ u : ℝ, ((L : ℝ) * (|u| * ‖convexMeasureDef_298 u‖) +
      (|G 0| + L * T) * Set.indicator (Set.Ici T) (fun u => ‖convexMeasureDef_298 u‖) u) =
      L * IsNormAbsIntegralLePred + (|G 0| + L * T) * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖ := by
    rw [integral_add (integrable_norm_abs_eq_lem.const_mul _)
      ((hk.norm.indicator measurableSet_Ici).const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_Ici, IsNormAbsIntegralLePred]
  rw [← zmodDef_48, h_step_hyp_14776, ← integral_sub (hk.const_mul _) hg0]
  refine norm_integral_le_of_norm_le hb (Eventually.of_forall (fun u => ?_))
  rw [← sub_mul, norm_mul]
  have hφ : 0 ≤ ‖convexMeasureDef_298 u‖ := norm_nonneg _
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  by_cases hu : u < T
  · have hpos : T - u ∈ Set.Ioi (0 : ℝ) := by simpa using hu
    have hnot : u ∉ Set.Ici T := by simpa using hu
    rw [Set.indicator_of_notMem hnot]
    simp only [IsIntegrableLtPred, Set.indicator_of_mem   hpos, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, mul_one, mul_zero, add_zero]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hd := hG.dist_le_mul T hT (T - u) (le_of_lt hpos)
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel] at hd
    calc |G T - G (T - u)| * ‖convexMeasureDef_298 u‖ ≤     (L * |u|) * ‖convexMeasureDef_298 u‖ :=
          mul_le_mul_of_nonneg_right hd hφ
      _ = L * (|u| * ‖convexMeasureDef_298 u‖) := by ring
  · have hnpos : T - u ∉ Set.Ioi (0 : ℝ) := by simpa using not_lt.1 hu
    have hmem : u ∈ Set.Ici T := by simpa using not_lt.1 hu
    rw [Set.indicator_of_mem hmem]
    simp only [IsIntegrableLtPred, Set.indicator_of_notMem hnpos, sub_zero, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := abs_le_lem_608 hG hT
    have h2 : 0 ≤ (L : ℝ) * (|u| * ‖convexMeasureDef_298     u‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 hφ]

theorem tendsto_norm_integral_eq_lem (a b : ℝ) :
    Tendsto (fun T : ℝ => (a + b * T) * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖) atTop (𝓝 0) := by
  have hm := integrable_norm_abs_eq_lem
  have htail : Tendsto (fun T : ℝ => ∫ u in Set.Ici T, |u| * ‖convexMeasureDef_298 u‖) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
      (F := fun T u => Set.indicator (Set.Ici T) (fun u : ℝ => |u| * ‖convexMeasureDef_298 u‖) u)
      (f := fun _ => (0 : ℝ)) (fun u => |u| * ‖convexMeasureDef_298 u‖)
      (Eventually.of_forall (fun T => (hm.indicator measurableSet_Ici).aestronglyMeasurable))
      (Eventually.of_forall (fun T => Eventually.of_forall (fun u => by
        rw [Real.norm_eq_abs]
        by_cases hu : u ∈ Set.Ici T
        · rw [Set.indicator_of_mem hu, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hu, abs_zero]
          positivity))) hm
      (Eventually.of_forall (fun u => tendsto_const_nhds.congr' ((eventually_gt_atTop u).mono
        (fun T hT => by
          have hu : u ∉ Set.Ici T := by simpa using hT
          exact (Set.indicator_of_notMem hu _).symm))))
    simp only [integral_zero] at h
    refine h.congr (fun T => ?_)
    rw [integral_indicator measurableSet_Ici]
  refine squeeze_zero_norm' ?_ (by simpa using htail.const_mul (|a| + |b|))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hI : 0 ≤ ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖ := setIntegral_nonneg measurableSet_Ici
    (fun u _ => norm_nonneg _)
  have h_step_hyp_51326 : T * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖ ≤ ∫ u in Set.Ici T, |u| * ‖convexMeasureDef_298 u‖ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_eq_lem_158.norm.integrableOn.const_mul T)
      hm.integrableOn measurableSet_Ici (fun u hu => ?_)
    have hu' : T ≤ u := hu
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hu' (norm_nonneg _)
  have hab : |a + b * T| ≤ (|a| + |b|) * T := by
    have := abs_add_le a (b * T)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)] at this
    nlinarith [abs_nonneg a]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hI]
  calc |a + b * T| * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖
      ≤ ((|a| + |b|) * T) * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖ :=
        mul_le_mul_of_nonneg_right hab hI
    _ = (|a| + |b|) * (T * ∫ u in Set.Ici T, ‖convexMeasureDef_298 u‖) := by ring
    _ ≤ (|a| + |b|) * ∫ u in Set.Ici T, |u| * ‖convexMeasureDef_298 u‖ :=
        mul_le_mul_of_nonneg_left h_step_hyp_51326 (by positivity)

theorem abs_eventually_of_cont_lem (hG : LipschitzOnWith L G (Set.Ici 0))
    (hF : ContinuousOn F {s : ℂ | 0 ≤ s.re})
    (h_deriv_sum_hyp_4 : ∀ s : ℂ, 0 < s.re →
      F s = ∫ t in Set.Ioi (0 : ℝ), (G t : ℂ) * Complex.exp (-s * t))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, |G T| ≤ L * IsNormAbsIntegralLePred + ε := by
  have hR := (tendsto_integral_eq_lem F).norm
  have ht := tendsto_norm_integral_eq_lem |G 0| (L : ℝ)
  rw [norm_zero] at hR
  filter_upwards [eventually_ge_atTop (0 : ℝ), hR.eventually (eventually_lt_nhds (half_pos hε)),
    ht.eventually (eventually_lt_nhds (half_pos hε))] with T hT h1 h2
  have hD := norm_abs_integral_le_lem hG hT
  rw [convex_measure_prop_of_cont_abs_lem hG hF h_deriv_sum_hyp_4 T] at hD
  have h_eq_hyp_6180 := norm_sub_norm_le (G T : ℂ) (∫ ξ : ℝ, convexMeasureDef_678 ξ *
    Complex.exp (2 * π * (T * ξ) * Complex.I) * F (2 * π * ξ * Complex.I))
  rw [Complex.norm_real, Real.norm_eq_abs] at h_eq_hyp_6180
  linarith

end AnalyticZeroFree
