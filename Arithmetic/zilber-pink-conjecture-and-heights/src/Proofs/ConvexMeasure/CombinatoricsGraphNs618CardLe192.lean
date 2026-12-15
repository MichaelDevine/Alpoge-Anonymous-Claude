module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEq292

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal

namespace AnalyticZeroFree.Field.ConvexMeasureNs1170
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem card_le_lem_192 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {MatrixLinearNs540 : ℝ} (h_le_hyp_5542 : 0 ≤ MatrixLinearNs540) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ MatrixLinearNs540) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => a m μ - c m μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) -
        2 * t * MatrixLinearNs540 ≤
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) := by
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have h_le_hyp_568 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : 0 ≤ k := h_le_hyp_568.le
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_step_hyp_16406
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have core_arithmetic_exists_lem_828 : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have h_step_hyp_38314 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_step_hyp_16406]; linarith
  set f : ℝ → ℝ := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => min t μ.toNNReal) μ : ℝ) with h_step_hyp_24744
  set q : ℝ → ℝ := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => a m μ - c m μ) μ : ℝ) *
    (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => min t μ.toNNReal) μ : ℝ) with h_step_hyp_4582
  set g : ℝ → ℝ := (Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with h_step_hyp_50890
  have hpf : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂zmodDef_38 p := by simp only [primeIntegralPrimeDef, h_step_hyp_24744]
  have hpq : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => a m μ - c m μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂zmodDef_38 p := by simp only [primeIntegralPrimeDef, h_step_hyp_4582]
  have val_fld_2332 : ∀ μ, (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [CoreArithmeticNs3182.card_eq_lem_292, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_step_hyp_24744, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [val_fld_2332 μ]
    · have hμ' : μ ∉ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      simp only [h_step_hyp_24744, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_step_hyp_4582, h_step_hyp_16406, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      simp only [h_step_hyp_4582, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min matrix_linear_exists_lem_1318 hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [h_step_hyp_50890]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) matrix_linear_exists_lem_1318)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨h_step_hyp_22498, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have abs_exists_lem_270 : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ h_le_hyp_568] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have h_step_hyp_15664 : g μ = 2 * t * μ := by
          simp only [h_step_hyp_50890]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨h_step_hyp_22498, hμB⟩, hμ⟩) _
        rw [h_step_hyp_15664]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [h_step_hyp_50890]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have artin_galois_exists_of_submodule_matrix_lem : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (zmodDef_38 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ artin_galois_exists_of_submodule_matrix_lem
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min matrix_linear_exists_lem_1318 hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := h_step_hyp_38314 μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 core_arithmetic_exists_lem_758
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have h_ideal_mem_hyp_54 : Integrable q (zmodDef_38 p) := by
    refine Integrable.of_bound ((((hdm.mul artin_galois_exists_of_submodule_matrix_lem).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min matrix_linear_exists_lem_1318 hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (core_arithmetic_exists_lem_828 μ) hm0)]
      exact mul_le_mul (h_step_hyp_38314 μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (zmodDef_38 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * MatrixLinearNs540)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_step_hyp_50890]
    by_cases hμ : μ ∈ Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂zmodDef_38 p ≤ 2 * t * MatrixLinearNs540 := by
    have h_mem_hyp_1406 : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ coeff_ne_zero_of_val_lem => by
      by_contra hc'
      exact coeff_ne_zero_of_val_lem (by
        simp only [h_step_hyp_50890]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_eq_of_prime_lem h_mem_hyp_1406]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_step_hyp_50890]
      by_cases hm : μ ∈ Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 MatrixLinearNs540 := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ))) ≤ MatrixLinearNs540 - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 MatrixLinearNs540) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = MatrixLinearNs540 - 0 := Real.volume_real_Icc_of_le h_le_hyp_5542
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 MatrixLinearNs540 ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂zmodDef_38 p ≤ ∫ μ, f μ ∂zmodDef_38 p :=
    integral_mono ((h_ideal_mem_hyp_54.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (h_ideal_mem_hyp_54.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end AnalyticZeroFree.Field.ConvexMeasureNs1170

namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T MatrixLinearNs540 : ℝ}

theorem convex_measure_prop_of_log_card_lem_68 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (h_step_hyp_15194 : ∀ m μ, (a m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ MatrixLinearNs540 ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ MatrixLinearNs540) :
    N.card * (t * mass_2 p n c + ∑ m ∈ Finset.range n,
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => a m μ - c m μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal)) - 50 * MatrixLinearNs540 ^ 2 * T ^ 2 ≤
      t * mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) -
        3 * t * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have prop_fld_1940 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with h_step_hyp_5224
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := le_trans (a 0 0).2 (h_step_hyp_15194 0 0)
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ MatrixLinearNs540) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := val_fld_2332 m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * mass_2 p n c ≤ mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) := by
    refine CoreArithmeticNs3182.card_le_lem_722 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (val_fld_2332 m μ h0).2
  have h_sum_hyp_258 : (t : ℝ) * (k * mass_2 p n c) ≤ t * mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC matrix_linear_exists_lem_1318
  have hP : k * ∑ m ∈ Finset.range n,
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => a m μ - c m μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) - 2 * n * t * MatrixLinearNs540 ≤
      ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => a m μ - c m μ) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) - 2 * t * MatrixLinearNs540 ≤
          primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min t μ.toNNReal) :=
      fun m _ => ConvexMeasureNs1170.card_le_lem_192 N hW ha hc m (hca m) hk h_le_hyp_5542 t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have h_log_le_hyp_966 : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_hyp_8126 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) ≤ k * MatrixLinearNs540 * T := by
    have h1 : ∀ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) ≤
        k * MatrixLinearNs540 * Real.log p :=
      fun m _ => CoreArithmeticNs3182.log_card_le_lem_112 N hW m (hca m) hk (hd m) (fun μ => h_step_hyp_15194 m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * MatrixLinearNs540 * Real.log p) ≤ k * MatrixLinearNs540 * T := by
      have : 0 ≤ k * MatrixLinearNs540 := by positivity
      nlinarith
    simp only [IsCardSumPrimeEqZeroPred]
    linarith
  have hG' : 3 * t * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * MatrixLinearNs540 ^ 2 * T := by
    have core_arithmetic_eq_lem_1694 : 0 < k - 2 := by linarith
    rw [div_le_iff₀ core_arithmetic_eq_lem_1694]
    have h1 : 3 * (t : ℝ) * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * MatrixLinearNs540 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * MatrixLinearNs540 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    have val_fld_2864 : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * MatrixLinearNs540 * T) ≤ 9 * MatrixLinearNs540 ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * MatrixLinearNs540 * T) = 3 * k * T * (t * MatrixLinearNs540) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * MatrixLinearNs540) ≤ 3 * k * T * MatrixLinearNs540 ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * MatrixLinearNs540 ^ 2 ≤ 9 * MatrixLinearNs540 ^ 2 * T * (k - 2) := by
        have : 0 ≤ MatrixLinearNs540 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * MatrixLinearNs540 ≤ 4 * MatrixLinearNs540 ^ 2 * T := by
    have h1 : (t : ℝ) * MatrixLinearNs540 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * MatrixLinearNs540) ≤ 2 * n * MatrixLinearNs540 ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * MatrixLinearNs540 ^ 2 ≤ 2 * (2 * T) * MatrixLinearNs540 ^ 2 := by
      have : 0 ≤ MatrixLinearNs540 ^ 2 := by positivity
      nlinarith
    nlinarith
  have h_step_hyp_26376 : 13 * MatrixLinearNs540 ^ 2 * T ≤ 50 * MatrixLinearNs540 ^ 2 * T ^ 2 := by
    have : 0 ≤ MatrixLinearNs540 ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end AnalyticZeroFree.Field
