module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureConeNs20

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section Cone

variable {E : Type*} [MetricSpace E] [CoreArithmeticNs3666 E] [CoreArithmeticNs176 E]

theorem convex_measure_le_lem_2686 (p : E) : norm_integral_eq_of_measurable_lem p = dist p 0 := by
  rw [← convex_measure_le_lem_3588 (0 : E) p, convex_measure_eq_lem_2438, dist_comm]

theorem artin_galois_le_lem_1096 (p r : E) : norm_integral_eq_of_measurable_lem (p ⊞₂ r) ≤ norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem r := by
  have h := convex_measure_eq_lem_7224 p r (0 : E) 0
  rw [convex_measure_eq_lem_2852] at h
  simpa only [← convex_measure_le_lem_2686] using h

theorem abs_le_lem_1398 (p r : E) :
    |norm_integral_eq_of_measurable_lem p ^ 2 - norm_integral_eq_of_measurable_lem r ^ 2| ≤ dist p r * (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem r) := by
  have h : |norm_integral_eq_of_measurable_lem p - norm_integral_eq_of_measurable_lem r| ≤ dist p r := by
    rw [convex_measure_le_lem_2686 p, convex_measure_le_lem_2686 r]
    exact abs_dist_sub_le p r 0
  have e : norm_integral_eq_of_measurable_lem p ^ 2 - norm_integral_eq_of_measurable_lem r ^ 2 = (norm_integral_eq_of_measurable_lem p - norm_integral_eq_of_measurable_lem r) * (norm_integral_eq_of_measurable_lem p + norm_integral_eq_of_measurable_lem r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _))

theorem abs_le_lem_662 (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (tensorLiouvilleDef_126 (f ⊞₂ g) Θ - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ) ∧
    |tensorLiouvilleDef_126 f (g ⊞₂ Θ) - tensorLiouvilleDef_126 f g - tensorLiouvilleDef_126 f Θ - (tensorLiouvilleDef_126 (f ⊞₂ g) Θ - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (norm_integral_eq_of_measurable_lem ((f ⊞₂ g) ⊞₂ Θ) + norm_integral_eq_of_measurable_lem (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := convex_measure_le_lem_3988 (f ⊞₂ g) Θ
  have h_eq_hyp_4308 := convex_measure_le_lem_3988 f g
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_3988 f (g ⊞₂ Θ)
  have h_eq_hyp_7454 := convex_measure_le_lem_3988 g Θ
  have core_arithmetic_le_lem_4728 := convex_measure_le_lem_3684 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have core_arithmetic_le_lem_2850 := convex_measure_le_lem_3684 f (f ⊞₂ g) Θ
  have e2 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 f g
  have core_arithmetic_le_lem_3670 := convex_measure_le_lem_3684 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have core_arithmetic_le_lem_3792 := convex_measure_le_lem_3684 (g ⊞₂ Θ) f g
  have matrix_linear_eq_lem_662 := CoreArithmeticNs2318.convex_measure_eq_lem_2582 g Θ
  have matrix_linear_eq_lem_8308 : tensorLiouvilleDef_126 Θ (g ⊞₂ Θ) = norm_integral_eq_of_measurable_lem Θ ^ 2 + tensorLiouvilleDef_126 Θ g := by
    rw [convex_measure_eq_lem_5090 g Θ]; exact CoreArithmeticNs2318.convex_measure_eq_lem_2582 Θ g
  have c1 := convex_measure_eq_lem_500 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := convex_measure_eq_lem_500 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have matrix_linear_eq_lem_12938 := convex_measure_eq_lem_500 (g ⊞₂ Θ) f
  have combinatoricsGraphDef_634 := convex_measure_eq_lem_500 (g ⊞₂ Θ) g
  have combinatoricsGraphDef_290 := convex_measure_eq_lem_500 (g ⊞₂ Θ) Θ
  have polynomial_rings_prop_lem_1164 := convex_measure_eq_lem_500 Θ g
  have hd := abs_le_lem_16 ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : tensorLiouvilleDef_126 f (g ⊞₂ Θ) - tensorLiouvilleDef_126 f g - tensorLiouvilleDef_126 f Θ - (tensorLiouvilleDef_126 (f ⊞₂ g) Θ - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ) =
      (norm_integral_eq_of_measurable_lem (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - norm_integral_eq_of_measurable_lem ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, h_eq_hyp_4308, polynomial_rings_not_lem_24, h_eq_hyp_7454]; ring
  rw [hA, abs_div, abs_two]
  have h3 := abs_le_lem_1398 (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem abs_le_lem_1266 (f g Θ : E) {K δ : ℝ} (hf : norm_integral_eq_of_measurable_lem f ≤ K) (hg : norm_integral_eq_of_measurable_lem g ≤ K) (hΘ : norm_integral_eq_of_measurable_lem Θ ≤ K)
    (hδ : tensorLiouvilleDef_126 (f ⊞₂ g) Θ - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ ≤ δ) :
    |tensorLiouvilleDef_126 (f ⊞₂ Θ) (g ⊞₂ Θ) - tensorLiouvilleDef_126 f g - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ - norm_integral_eq_of_measurable_lem Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (convex_measure_eq_zero_lem_728 f).trans hf
  obtain ⟨d1, a1⟩ := abs_le_lem_662 f g Θ
  obtain ⟨d2, a2⟩ := abs_le_lem_662 (g ⊞₂ Θ) f Θ
  have prop_fld_1244 : 0 ≤ tensorLiouvilleDef_126 (f ⊞₂ g) Θ - tensorLiouvilleDef_126 f Θ - tensorLiouvilleDef_126 g Θ := by
    have := convex_measure_le_lem_3684 Θ f g
    rw [convex_measure_eq_lem_500 Θ f, convex_measure_eq_lem_500 Θ g, convex_measure_eq_lem_500 Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : norm_integral_eq_of_measurable_lem ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := artin_galois_le_lem_1096 (f ⊞₂ g) Θ; have := artin_galois_le_lem_1096 f g; linarith
  have hP2 : norm_integral_eq_of_measurable_lem (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := artin_galois_le_lem_1096 f (g ⊞₂ Θ); have := artin_galois_le_lem_1096 g Θ; linarith
  have h_step_hyp_9322 : norm_integral_eq_of_measurable_lem (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := artin_galois_le_lem_1096 ((g ⊞₂ Θ) ⊞₂ f) Θ; have := artin_galois_le_lem_1096 (g ⊞₂ Θ) f
    have := artin_galois_le_lem_1096 g Θ; linarith
  have h_le_hyp_5894 : norm_integral_eq_of_measurable_lem ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := artin_galois_le_lem_1096 (g ⊞₂ Θ) (f ⊞₂ Θ); have := artin_galois_le_lem_1096 g Θ
    have := artin_galois_le_lem_1096 f Θ; linarith
  have e1 : |tensorLiouvilleDef_126 f (g ⊞₂ Θ) - tensorLiouvilleDef_126 f g - tensorLiouvilleDef_126 f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (norm_integral_eq_of_measurable_lem ((f ⊞₂ g) ⊞₂ Θ) + norm_integral_eq_of_measurable_lem (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : tensorLiouvilleDef_126 ((g ⊞₂ Θ) ⊞₂ f) Θ - tensorLiouvilleDef_126 (g ⊞₂ Θ) Θ - tensorLiouvilleDef_126 f Θ ≤ δ + K * √(2 * δ) := by
    have core_arithmetic_le_lem_4728 := convex_measure_le_lem_66 Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have h_step_hyp_50370 : tensorLiouvilleDef_126 Θ ((f ⊞₂ g) ⊞₂ Θ) = norm_integral_eq_of_measurable_lem Θ ^ 2 + tensorLiouvilleDef_126 Θ (f ⊞₂ g) := by
      rw [convex_measure_eq_lem_5090 (f ⊞₂ g) Θ]; exact CoreArithmeticNs2318.convex_measure_eq_lem_2582 Θ (f ⊞₂ g)
    have h_finrank_eq_hyp_16 : tensorLiouvilleDef_126 Θ (g ⊞₂ Θ) = norm_integral_eq_of_measurable_lem Θ ^ 2 + tensorLiouvilleDef_126 Θ g := by
      rw [convex_measure_eq_lem_5090 g Θ]; exact CoreArithmeticNs2318.convex_measure_eq_lem_2582 Θ g
    have h_diff_on_diff_hyp_6 : norm_integral_eq_of_measurable_lem Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [convex_measure_eq_lem_5090 (g ⊞₂ Θ) f, convex_measure_eq_lem_500 (f ⊞₂ (g ⊞₂ Θ)) Θ, convex_measure_eq_lem_500 (g ⊞₂ Θ) Θ, h_finrank_eq_hyp_16, convex_measure_eq_lem_500 Θ g]
    rw [convex_measure_eq_lem_500 Θ (f ⊞₂ g)] at h_step_hyp_50370
    linarith
  have h_le_hyp_13390 : 0 ≤ tensorLiouvilleDef_126 ((g ⊞₂ Θ) ⊞₂ f) Θ - tensorLiouvilleDef_126 (g ⊞₂ Θ) Θ - tensorLiouvilleDef_126 f Θ := by
    have := convex_measure_le_lem_3684 Θ (g ⊞₂ Θ) f
    rw [convex_measure_eq_lem_500 Θ (g ⊞₂ Θ), convex_measure_eq_lem_500 Θ f, convex_measure_eq_lem_500 Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have det_eq_lem_132 := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have val_fld_5152 : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |tensorLiouvilleDef_126 (g ⊞₂ Θ) (f ⊞₂ Θ) - tensorLiouvilleDef_126 (g ⊞₂ Θ) f - tensorLiouvilleDef_126 (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (norm_integral_eq_of_measurable_lem (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + norm_integral_eq_of_measurable_lem ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul val_fld_5152 (by linarith) (add_nonneg (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)) det_eq_lem_132
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := convex_measure_eq_lem_500 (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := convex_measure_eq_lem_500 (g ⊞₂ Θ) f
  have matrix_linear_eq_lem_12938 : tensorLiouvilleDef_126 (g ⊞₂ Θ) Θ = norm_integral_eq_of_measurable_lem Θ ^ 2 + tensorLiouvilleDef_126 g Θ := by
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5090 g Θ, CoreArithmeticNs2318.convex_measure_eq_lem_2582, convex_measure_eq_lem_500 Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem abs_le_lem_1202 (j c Θ : E) (hc : tensorLiouvilleDef_126 c Θ = 0) :
    |tensorLiouvilleDef_126 j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (norm_integral_eq_of_measurable_lem (j ⊞₂ Θ) + norm_integral_eq_of_measurable_lem (c ⊞₂ Θ)) + |norm_integral_eq_of_measurable_lem j ^ 2 - norm_integral_eq_of_measurable_lem c ^ 2|) / 2 := by
  have h := abs_le_lem_1398 (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [convex_measure_le_lem_3988 j Θ, convex_measure_le_lem_3988 c Θ, hc] at h
  have e : norm_integral_eq_of_measurable_lem j ^ 2 + norm_integral_eq_of_measurable_lem Θ ^ 2 + 2 * tensorLiouvilleDef_126 j Θ - (norm_integral_eq_of_measurable_lem c ^ 2 + norm_integral_eq_of_measurable_lem Θ ^ 2 + 2 * 0) =
      2 * tensorLiouvilleDef_126 j Θ + (norm_integral_eq_of_measurable_lem j ^ 2 - norm_integral_eq_of_measurable_lem c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (norm_integral_eq_of_measurable_lem j ^ 2 - norm_integral_eq_of_measurable_lem c ^ 2), le_abs_self (norm_integral_eq_of_measurable_lem j ^ 2 - norm_integral_eq_of_measurable_lem c ^ 2)]

end Cone

section CoreArithmeticNs920

theorem integrable_eq_of_measurable_lem_8 {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (core_arithmetic_eq_lem_3242 : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast core_arithmetic_eq_lem_3242 m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem integrable_eq_lem_108 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n a b = sumIntegralDef n b a := by
  unfold sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem convex_measure_eq_of_integrable_lem_22 {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (h_integrable_hyp_130 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (h_le_hyp_2164 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    sumIntegralDef n c ((1 / 2 : ℝ≥0) • (a + b)) = (sumIntegralDef n c a + sumIntegralDef n c b) / 2 := by
  unfold sumIntegralDef
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h_integrable_hyp_130 m).const_mul _) ((h_le_hyp_2164 m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem log_le_of_zmod_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc Q c) {Z : towerBound → ZMod Q} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) : sumIntegralDef sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, h_step_hyp_36616, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω (J.names Z IsConvexMeasureExistsPred82) sc.abs_le_lem_196
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P h_step_hyp_36616
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [(sc.computable_exists_lem_38 P h_step_hyp_36616).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.computable_exists_lem_38 P h_step_hyp_36616).1, (sc.computable_exists_lem_38 P h_step_hyp_36616).2]⟩
  exact log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs

end CoreArithmeticNs920

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureConeNs20
