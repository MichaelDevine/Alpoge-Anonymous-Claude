module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1202

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem exp_abs_le_lem_20 {g : CoreArithmeticNs2422} {a b : ℕ → ℝ → ℝ≥0} (ht : g.CoreArithmeticNs2604 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (h_eq_hyp_8490 : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have h_deriv_hyp_28 : (0 : ℝ) ≤ b m μ := (b m μ).2
    have polynomial_rings_lt_lem_106 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast h_eq_hyp_8490 m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.convex_measure_eq_zero_of_exp_lem ht m hI]
    simp

private theorem integrable_exp_integral_eq_lem (g : CoreArithmeticNs2422) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.val_fld_5168
  have h_le_hyp_13302 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.val_fld_6058; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_le_hyp_13302, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_le_hyp_13302)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem integrable_eq_of_measurable_lem_38 {g : CoreArithmeticNs2422} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.CoreArithmeticNs2604 a) (h1 : ∀ m μ, a m μ ≤ 1) (h_eq_hyp_8490 : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (integrable_exp_integral_eq_lem g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact exp_abs_le_lem_20 ht h1 h_eq_hyp_8490 m hμ

private theorem integral_le_of_measurable_abs_lem {g : CoreArithmeticNs2422} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.CoreArithmeticNs2604 a) (ht' : g.CoreArithmeticNs2604 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_eq_hyp_8490 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have core_arithmetic_le_lem_4728 := integrable_eq_of_measurable_lem_38 ha ha ht h1 h1 m
  have core_arithmetic_le_lem_2850 := integrable_eq_of_measurable_lem_38 ha' ha' ht' h_eq_hyp_8490 h_eq_hyp_8490 m
  have core_arithmetic_le_lem_3670 := integrable_eq_of_measurable_lem_38 ha ha' ht h1 h_eq_hyp_8490 m
  obtain ⟨val_eq_of_prime_lem_22, h_step_hyp_60740⟩ := integrable_exp_integral_eq_lem g
  have core_arithmetic_le_lem_5274 : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    core_arithmetic_le_lem_4728.add core_arithmetic_le_lem_2850
  rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_const_mul, ← integral_sub core_arithmetic_le_lem_5274 (core_arithmetic_le_lem_3670.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.convex_measure_eq_zero_of_exp_lem ht m hI,
        g.convex_measure_eq_zero_of_exp_lem ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (core_arithmetic_le_lem_5274.sub (core_arithmetic_le_lem_3670.const_mul 2)) (val_eq_of_prime_lem_22.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, h_step_hyp_60740]
        ring

theorem convex_measure_le_of_measurable_abs_lem_2 {g : CoreArithmeticNs2422} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.CoreArithmeticNs2604 a) (ht' : g.CoreArithmeticNs2604 a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_eq_hyp_8490 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    sumIntegralDef n a a + sumIntegralDef n a' a' - 2 * sumIntegralDef n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold sumIntegralDef
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => integral_le_of_measurable_abs_lem ha ha' ht ht' h1 h_eq_hyp_8490 hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem convex_measure_le_of_zmod_lem_108 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    (J' : w.ConvexMeasureNs1206 sc q a') {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      sumIntegralDef sc.n a a + sumIntegralDef sc.n a' a' - 2 * sumIntegralDef sc.n a a' + 400 * sc.e * sc.T := by
  rw [CoreArithmeticNs3666.abs_le_lem_16]
  have h1 := abs_le.1 (J.abs_le_of_zmod_lem w hX)
  have h2 := abs_le.1 (J'.abs_le_of_zmod_lem w hX)
  have h3 := abs_le.1 (J.abs_le_lem_896 w J' hX)
  have he := sc.polynomial_rings_lt_lem_40
  have hT := sc.artin_galois_le_lem_1846
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ArtinDedekindLSeries.ConvexMeasureNs1202

end
