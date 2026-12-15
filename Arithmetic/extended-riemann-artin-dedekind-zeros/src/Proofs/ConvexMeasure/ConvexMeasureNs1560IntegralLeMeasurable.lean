module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.ConvexMeasure.ConvexMeasureHelpersNsHelpersConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1560

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem integral_le_of_measurable_exp_lem {g : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0}
    (hz : ∀ m μ, μ ∉ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) → a m μ = 0) (h1 : ∀ m μ, a m μ ≤ 1)
    (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.val_fld_5168
  have h_le_hyp_13302 : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.val_fld_6058; positivity))
  set f : ℝ → ℝ := fun μ => (a m μ : ℝ) * a m μ / μ
  set u : ℝ → ℝ := (Set.Ioc g.β B).indicator fun μ => μ⁻¹
  have hfu : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ u μ := by
    intro μ hμ
    by_cases hI : μ ∈ Set.Ioc g.β B
    · simp only [f, u, Set.indicator_of_mem hI]
      have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
      have h_eq_hyp_8490 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
      rw [div_eq_mul_inv]
      have : (a m μ : ℝ) * a m μ ≤ 1 := by nlinarith
      have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
      nlinarith
    · simp only [f, u, Set.indicator_of_notMem hI, hz m μ hI]
      simp
  have hf_meas : Measurable f := by
    have := hm m
    fun_prop
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
    have core_arithmetic_eq_zero_lem_46 : 0 ≤ f μ := by
      simp only [f]
      have : (0 : ℝ) ≤ μ := le_of_lt hμ
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg core_arithmetic_eq_zero_lem_46]
    exact hfu μ hμ
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ ≤ ∫ μ in Set.Ioi (0 : ℝ), u μ :=
        setIntegral_mono_on hf_int hu_int measurableSet_Ioi hfu
    _ = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_le_hyp_13302, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_le_hyp_13302)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]


def convexMeasureDef_334 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : CoreArithmeticNs2422 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + val_fld_1420
  val_fld_5168 := mul_pos g.val_fld_5168 (Real.exp_pos _)
  val_fld_6058 := g.val_fld_6058
  prop_fld_1322 := g.prop_fld_1322

theorem exp_eq_lem_36 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 : ℕ} (artin_galois_exists_lem_838 : kl ≤ i₀) :
    Set.Ioc (convexMeasureDef_334 g i₀ kl val_fld_1420).β ((convexMeasureDef_334 g i₀ kl val_fld_1420).β *
      Real.exp ((convexMeasureDef_334 g i₀ kl val_fld_1420).K * (convexMeasureDef_334 g i₀ kl val_fld_1420).η)) = IsExpEqPred g i₀ kl val_fld_1420 := by
  unfold IsExpEqPred convexMeasureDef_334
  dsimp only
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast [Nat.cast_sub artin_galois_exists_lem_838]
  ring

theorem convex_measure_le_of_log_lem_8 {g : CoreArithmeticNs2422} {n i₀ kl val_fld_1420 : ℕ} {ε : ℝ} (artin_galois_exists_lem_838 : kl ≤ i₀) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1 / 10)
    (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / g.η⌉₊) (h_le_hyp_2592 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    sumIntegralDef n (Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))) (Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))) ≤ n * ε⁻¹ := by
  have hz : ∀ j μ, μ ∉ Set.Ioc (convexMeasureDef_334 g i₀ kl val_fld_1420).β ((convexMeasureDef_334 g i₀ kl val_fld_1420).β *
      Real.exp ((convexMeasureDef_334 g i₀ kl val_fld_1420).K * (convexMeasureDef_334 g i₀ kl val_fld_1420).η)) → Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)) j μ = 0 := by
    intro j μ hμ
    rw [exp_eq_lem_36 artin_galois_exists_lem_838] at hμ
    simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  have h1 : ∀ j μ, Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
    intro j μ
    simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · by_cases h : μ ∈ IsExpEqPred g i₀ kl val_fld_1420 <;> simp [Set.indicator, h]
    · exact zero_le_one
  have hm : ∀ j, Measurable (Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)) j) := by
    intro j
    simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact measurable_const.indicator (by unfold IsExpEqPred; exact measurableSet_Ioc)
    · exact measurable_const
  have hK : ((convexMeasureDef_334 g i₀ kl val_fld_1420).K : ℝ) * (convexMeasureDef_334 g i₀ kl val_fld_1420).η ≤ ε⁻¹ := by
    have hη := g.val_fld_6058
    have h_le_hyp_6070 := g.prop_fld_1322
    have h_step_hyp_32868 : (10 : ℝ) ≤ ε⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hε]
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
    have val_fld_1682 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [h_le_hyp_2592]
      exact Nat.ceil_lt_add_one (div_nonneg h_ne_zero_hyp_608 hη.le)
    have norm_le_lem_26 : (val_fld_1420 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [h_ne_hyp_194]
      exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_884 hη.le)
    show ((kl + val_fld_1420 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  unfold sumIntegralDef
  calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)) j μ : ℝ) * Cone.IsPrimeZmodLtPred4 n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0)) j μ / μ
      ≤ ∑ _j ∈ Finset.range n, ε⁻¹ :=
        Finset.sum_le_sum fun j _ => (integral_le_of_measurable_exp_lem hz h1 hm j).trans hK
    _ = n * ε⁻¹ := by simp

theorem convex_measure_le_of_zmod_lem_96 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc sc' : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc')
    (hn : sc'.n = m) {q : ℕ} [NeZero q] (J : w.ConvexMeasureNs1206 sc' q (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))))
    {Z : towerBound → ZMod q} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) : norm_integral_eq_of_measurable_lem (J.Y Z) ≤ 2 * Θ := by
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := hT
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (ConvexMeasureNs1482.ConvexMeasureNs1524.small sc'.T sc'.e h_le_hyp_264 h_ideal_eq_hyp_18).1
  have h1 := (abs_le.1 (J.abs_le_of_zmod_lem w IsConvexMeasureExistsPred82)).2
  have h2 := convex_measure_le_of_log_lem_8 (n := sc'.n) hS.submodule_le_lem_178 hS.ε_pos hS.card_le_lem_534 hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212
  have hΘ := hS.core_arithmetic_le_lem_686
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have h3 : (sc'.n : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
    rw [hn, sq]
    exact mul_le_mul hm hS.prop_fld_1544 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
  have h4 : norm_integral_eq_of_measurable_lem (J.Y Z) ^ 2 ≤ (2 * Θ) ^ 2 := by nlinarith
  have h0 := convex_measure_eq_zero_lem_728 (J.Y Z)
  nlinarith

theorem convex_measure_prop_of_zmod_lem_26 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc sc' : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))))
    (j : MatrixLinearNs1586 κ m → Fin (m + 1)) (Z : towerBound → ∀ α : MatrixLinearNs1586 κ m, ZMod (Q' (j α))) (IsConvexMeasureExistsPred82 : ∀ α, MatrixLinearNs1134 fun o => Z o α) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α : MatrixLinearNs1586 κ m => ((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ ^ 5 := by
  refine (ArtinDedekindLSeries.ConvexMeasureHelpersNs.sum_le_lem_1362 _ _).trans ?_
  have hΘ := hS.core_arithmetic_le_lem_686
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ := hS.val_fld_5624
  have artin_galois_eq_lem_548 : ∀ α : MatrixLinearNs1586 κ m, norm_integral_eq_of_measurable_lem (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α) ≤ Θ * (2 * Θ) := by
    intro α
    rw [convex_measure_eq_lem_6884]
    have hc : (((m : ℝ≥0) - (α.2 : ℕ) : ℝ≥0) : ℝ) ≤ Θ :=
      le_trans (by exact_mod_cast (tsub_le_self : (m : ℝ≥0) - (α.2 : ℕ) ≤ m)) hm
    exact mul_le_mul hc (convex_measure_le_of_zmod_lem_96 hS hT hn (K (j α)) (IsConvexMeasureExistsPred82 α)) (convex_measure_eq_zero_lem_728 _) (by linarith)
  have h_card_le_hyp_188 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_eq_hyp_6070 : Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ ^ 5 := by
    have mvpoly_poly_eq_lem_1986 : Θ + 1 ≤ 2 * Θ := by linarith
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    calc Θ * (Θ + 1) * (Θ * (2 * Θ)) ≤ Θ * (2 * Θ) * (Θ * (2 * Θ)) := by gcongr
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr; linarith
      _ = Θ ^ 5 := by ring
  calc ∑ α : MatrixLinearNs1586 κ m, norm_integral_eq_of_measurable_lem (((m : ℝ≥0) - (α.2 : ℕ)) • (K (j α)).Y fun o => Z o α)
      ≤ ∑ _α : MatrixLinearNs1586 κ m, Θ * (2 * Θ) := Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α
    _ = (κ * (m + 1) : ℝ) * (Θ * (2 * Θ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ Θ * (Θ + 1) * (Θ * (2 * Θ)) := mul_le_mul_of_nonneg_right h_card_le_hyp_188 (by positivity)
    _ ≤ Θ ^ 5 := h_eq_hyp_6070

theorem convex_measure_prop_lem_362 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc sc' : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ}
    {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc')
    (hn : sc'.n = m) {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))))
    (v : Node2) (X : towerBound → MatrixLinearNs796 (κ := κ) Q') (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_134 (κ := κ) K v).Y X) ≤ Θ ^ 5 := by
  cases v with
  | some b =>
    exact convex_measure_prop_of_zmod_lem_26 hS hT hn K (fun α => α.2) (fun o => combinatorics_graph_eq_lem_26 b (X o))
      ((convex_measure_iff_lem_316 (E := fun α o => combinatorics_graph_eq_lem_26 (κ := κ) b (X o) α)).1
        (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b)) X hX)).1
  | none =>
    exact convex_measure_prop_of_zmod_lem_26 hS hT hn K (fun α => Fin.rev α.2) (fun o => bijZmodDef (X o))
      ((convex_measure_iff_lem_316 (E := fun α o => bijZmodDef (X o) α)).1
        (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) X hX)).1

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1560
