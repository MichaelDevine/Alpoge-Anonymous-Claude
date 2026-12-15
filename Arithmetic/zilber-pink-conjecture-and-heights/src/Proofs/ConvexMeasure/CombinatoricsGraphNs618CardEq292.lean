module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod52
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart7
public import Proofs.ConvexMeasure.ConvexMeasureNs60LogEqPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.CoreArithmeticNs3182
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
  {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open AnalyticZeroFree.Cone in
theorem card_eq_lem_292 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [sumZmodZmodDef_20, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open AnalyticZeroFree.Cone in
theorem card_le_lem_304 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [card_eq_lem_292]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have artin_galois_exists_of_submodule_matrix_lem : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [artin_galois_exists_of_submodule_matrix_lem]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have artin_galois_exists_of_submodule_matrix_lem : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [artin_galois_exists_of_submodule_matrix_lem]
    have abs_exists_lem_270 : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ core_arithmetic_exists_lem_758] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open AnalyticZeroFree.Cone PlacedTensorLiouville.MatrixLinearNs1650 MeasureTheory in
theorem card_integral_le_lem_8 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min hi.toNNReal μ.toNNReal) := by
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have h_lt_hyp_202 : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_step_hyp_16406
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have core_arithmetic_exists_lem_828 : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have h_step_hyp_38314 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_step_hyp_16406]; linarith
  set f : ℝ → ℝ := fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with h_step_hyp_24744
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with h_step_hyp_26382
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with h_step_hyp_52200
  have h_le_hyp_9302 : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂zmodDef_38 p := by
    simp only [primeIntegralPrimeDef, h_step_hyp_24744]
  have val_fld_2332 : ∀ μ, 0 < μ → (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [card_eq_lem_292, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_step_hyp_24744, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ h_lt_hyp_202.le, Real.coe_toNNReal _ hμ0.le]
      rw [val_fld_2332 μ hμ0]
    · have hμ' : μ ∉ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      simp only [h_step_hyp_24744, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have h_cont_hyp_52 : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (card_le_lem_304 N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [val_fld_2332 μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (card_le_lem_304 N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [val_fld_2332 μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [h_step_hyp_52200]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [h_step_hyp_26382, Set.indicator_of_mem hμ]
      exact h2
    · simp only [h_step_hyp_26382, h_step_hyp_52200, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have h_integrable_hyp_78 : Integrable g1 (zmodDef_38 p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_step_hyp_26382]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := core_arithmetic_exists_lem_828 μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := h_step_hyp_38314 μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this core_arithmetic_exists_lem_758
      have h2 : 0 ≤ k * d μ := mul_nonneg core_arithmetic_exists_lem_758 (core_arithmetic_exists_lem_828 μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have h_integrable_hyp_82 : Integrable g2 (zmodDef_38 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_step_hyp_52200]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (zmodDef_38 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min h_lt_hyp_202.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := h_cont_hyp_52 μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (h_step_hyp_38314 μ) core_arithmetic_exists_lem_758
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have h_ne_zero_hyp_1964 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [h_step_hyp_26382]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂zmodDef_38 p = k * ∫ μ in matrix_linear_eq_lem_80 p, d μ := by
    rw [integral_eq_of_prime_lem h_ne_zero_hyp_1964]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_step_hyp_26382]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), h_step_hyp_47430,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂zmodDef_38 p ≤ 2 * hi ^ 2 := by
    have h_ne_zero_hyp_292 : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [h_step_hyp_52200]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_eq_of_prime_lem h_ne_zero_hyp_292]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_step_hyp_52200]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in matrix_linear_eq_lem_80 p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂zmodDef_38 p - ∫ μ, g2 μ ∂zmodDef_38 p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂zmodDef_38 p := (integral_sub h_integrable_hyp_78 h_integrable_hyp_82).symm
    _ ≤ ∫ μ, f μ ∂zmodDef_38 p := integral_mono (h_integrable_hyp_78.sub h_integrable_hyp_82) hfi fun μ => hfg μ
    _ = _ := h_le_hyp_9302.symm

open AnalyticZeroFree.Cone PlacedTensorLiouville.MatrixLinearNs1650 MeasureTheory in
theorem log_card_le_lem_112 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi MatrixLinearNs540 : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (val_fld_3706 : ∀ μ, (a m μ : ℝ) ≤ MatrixLinearNs540) :
    primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) ≤ N.card * MatrixLinearNs540 * Real.log p := by
  have h_step_hyp_47430 : matrix_linear_eq_lem_80 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := le_trans (a m 0).2 (val_fld_3706 0)
  have matrix_linear_exists_lem_288 : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * MatrixLinearNs540 := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ']
      have h1 := (card_le_lem_304 N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ MatrixLinearNs540 := by
        have := val_fld_3706 μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * MatrixLinearNs540 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ matrix_linear_eq_lem_80 p := h_step_hyp_47430 ▸ hμ
      rw [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * MatrixLinearNs540 : ℝ) ∂zmodDef_38 p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
    _ = N.card * MatrixLinearNs540 * Real.log p := by
        rw [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228]; ring

open AnalyticZeroFree.Cone PlacedTensorLiouville.MatrixLinearNs1650 MeasureTheory in
theorem card_le_lem_722 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * mass_2 p n c ≤ mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := card_eq_zero_lem_56 (N := N) hW ha hc hac hk hd
  have h_step_hyp_42160 : ConvexMeasureNs1910 n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) :=
    convex_measure_prop_lem_330 hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.mass_2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [primeIntegralPrimeDef_2]
  rw [← integral_const_mul]
  refine integral_mono ((matrix_linear_exists_lem_1090 (convex_measure_eq_lem_460 hc i).1).const_mul _) (matrix_linear_exists_lem_1090 (convex_measure_eq_lem_460 h_step_hyp_42160 i).1) fun μ => ?_
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ IsCardLePred66 N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

open Classical AnalyticZeroFree.Cone PlacedTensorLiouville.MatrixLinearNs1650 in
theorem convex_measure_prop_of_log_card_lem_62 (hW : IsConvexMeasureIffPred8) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) :
    2 * N.card * (hi * sumPrimeDef_6 p n (fun b' : σ₁ => b (some (.inr b'))) + sumIntegralDef_4 p n (b none) (b (some (.inr j)))) -
        100 * MatrixLinearNs540 ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * mass_2 p n (primeSumZmodDef_8 N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), mass_2 p n (b (some (.inr b'))) -
          3 * hi.toNNReal * IsCardSumPrimeEqZeroPred p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with h_step_hyp_44200
  set c := b (some (.inr j)) with h_step_hyp_53444
  have ha := hb none
  have hc := hb (some (.inr j))
  have h_lt_hyp_202 : 0 < hi := lt_of_lt_of_le hlo hlh
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := le_trans h_lt_hyp_202.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202.le
  rw [ht]
  have prop_fld_1940 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with h_step_hyp_5224
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := val_fld_2332
  have hC : k * mass_2 p n c ≤ mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) := by
    refine card_le_lem_722 N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (val_fld_2332 m μ h0).2
  have hP : k * sumIntegralDef_4 p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => card_integral_le_lem_8 N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [sumIntegralDef_4]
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
      fun m _ => log_card_le_lem_112 N hW m (hca m) hk (hd m) (fun μ => val_fld_3706 none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * MatrixLinearNs540 * Real.log p) ≤ k * MatrixLinearNs540 * T := by
      have : 0 ≤ k * MatrixLinearNs540 := by positivity
      nlinarith
    simp only [IsCardSumPrimeEqZeroPred]
    linarith
  have hG' : 3 * hi * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * MatrixLinearNs540 ^ 2 * T := by
    have core_arithmetic_eq_lem_1694 : 0 < k - 2 := by linarith
    rw [div_le_iff₀ core_arithmetic_eq_lem_1694]
    have h1 : 3 * hi * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * MatrixLinearNs540 * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * MatrixLinearNs540 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    have val_fld_2864 : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * MatrixLinearNs540 * T) ≤ 9 * MatrixLinearNs540 ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * MatrixLinearNs540 * T) = 3 * k * T * (hi * MatrixLinearNs540) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * MatrixLinearNs540) ≤ 3 * k * T * MatrixLinearNs540 ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * MatrixLinearNs540 ^ 2 ≤ 9 * MatrixLinearNs540 ^ 2 * T * (k - 2) := by
        have : 0 ≤ MatrixLinearNs540 ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : sumPrimeDef_6 p n (fun b' : σ₁ => b (some (.inr b'))) =
      mass_2 p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), mass_2 p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', sumPrimeDef_6, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have h_step_hyp_22378 : 4 * n * hi ^ 2 + 18 * MatrixLinearNs540 ^ 2 * T ≤ 100 * MatrixLinearNs540 ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * MatrixLinearNs540 ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : MatrixLinearNs540 ^ 2 * T ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have prop_fld_2190 : hi * (k * mass_2 p n c) ≤ hi * mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC h_lt_hyp_202.le
  nlinarith

end AnalyticZeroFree.CoreArithmeticNs3182
