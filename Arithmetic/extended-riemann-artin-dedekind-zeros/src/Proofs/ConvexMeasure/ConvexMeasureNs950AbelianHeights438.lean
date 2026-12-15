module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [CoreArithmeticExtendNs4 L]

theorem abelian_heights_prop_lem_438 (hm : mass_2 L = 1) (x : FilteredRingGrading L) : IsProbabilityMeasure x.schemes_curves_eq_lem_2 := by
  refine ⟨?_⟩
  have h := FilteredRingGrading.convex_measure_eq_lem_3834 x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem abs_le_lem_1816 (hm : mass_2 L = 1) {x : FilteredRingGrading L} {M : ℝ} (h : ConvexMeasureExactNs x M) :
    ∀ᵐ t ∂x.schemes_curves_eq_lem_2, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have h_abs_lt_hyp_26 : x.schemes_curves_eq_lem_2 (Set.Iio (-M)) = 0 := by
    have e := FilteredRingGrading.integrable_integral_lt_lem_4 x (-M)
    rw [hlo, show val (⊤ : L) = mass_2 L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_step_hyp_5800 : ∀ a > M, x.schemes_curves_eq_lem_2 (Set.Ici a) = 0 := by
    intro a ha
    have e := FilteredRingGrading.convex_measure_eq_lem_1800 x a
    rw [hhi a ha, CoreArithmeticExtendNs4.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_integrable_hyp_86 : x.schemes_curves_eq_lem_2 (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => h_step_hyp_5800 _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null h_abs_lt_hyp_26 h_integrable_hyp_86)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem measurable_exp_integral_le_lem (x : FilteredRingGrading L) : ∫ t, t ∂x.schemes_curves_eq_lem_2 = x.integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integral_eq_lem_418 x x, ← FilteredRingGrading.convex_measure_eq_lem_5260 x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem exp_le_of_integral_lem (hm : mass_2 L = 1) {x : FilteredRingGrading L} {M s K : ℝ} (hM : ConvexMeasureExactNs x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.schemes_curves_eq_lem_2 ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.schemes_curves_eq_lem_2 ≤ K) (T : ℝ≥0) :
    dist x (x.convex_measure_le_lem_8 T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := abelian_heights_prop_lem_438 hm x
  have supp_coeff_le_of_mvpoly_poly_lem_80 := abs_le_lem_1816 hm hM
  rw [FilteredRingGrading.measurable_abs_integral_le_lem_2]
  have hT : (0 : ℝ) ≤ T := T.2
  have h_eq_hyp_2712 : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.schemes_curves_eq_lem_2 := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [supp_coeff_le_of_mvpoly_poly_lem_80] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.schemes_curves_eq_lem_2 :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [supp_coeff_le_of_mvpoly_poly_lem_80] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have h_eq_hyp_322 : ∀ᵐ a ∂x.schemes_curves_eq_lem_2, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [supp_coeff_le_of_mvpoly_poly_lem_80] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.schemes_curves_eq_lem_2
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.schemes_curves_eq_lem_2 :=
          integral_mono_ae hL (((h_eq_hyp_2712 s).add (h_eq_hyp_2712 (-s))).const_mul _) h_eq_hyp_322
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.schemes_curves_eq_lem_2 + ∫ a, Real.exp (-s * a) ∂x.schemes_curves_eq_lem_2) := by
          rw [integral_const_mul, integral_add (h_eq_hyp_2712 s) (h_eq_hyp_2712 (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end ArtinDedekindLSeries.ConvexMeasureNs950
