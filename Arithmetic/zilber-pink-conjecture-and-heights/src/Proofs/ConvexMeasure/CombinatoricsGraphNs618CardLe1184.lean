module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod52
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1320
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem card_le_lem_1184 (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold sumZmodZmodDef_20
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have core_arithmetic_prop_lem_2620 : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact core_arithmetic_prop_lem_2620
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem combinatorics_graph_le_lem_2556 (hk : 3 ≤ N.card) {MatrixLinearNs540 lo hi : ℝ} (m : ℕ) (μ : ℝ) (val_fld_3706 : (a m μ : ℝ) ≤ MatrixLinearNs540)
    (hca : c m μ ≤ a m μ)
    (val_fld_2332 : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) :
    N.card * lo * (a m μ : ℝ) - MatrixLinearNs540 ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have schemes_curves_mem_lem_272 : 1 ≤ N.card := by omega
  have h_le_hyp_5810 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_le_hyp_4732 : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := card_le_lem_1184 (N := N) (a := a) (c := c) schemes_curves_mem_lem_272 m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ MatrixLinearNs540 ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨h_step_hyp_36690, h_step_hyp_31348⟩, core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := val_fld_2332 hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo h_step_hyp_36690
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have h_step_hyp_3686 : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have h_le_hyp_5516 : 2 * μ ≤ N.card * D := by
      have h_lt_hyp_660 : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ h_lt_hyp_660] at core_arithmetic_eq_lem_3242
      linarith
    have hG : (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold sumZmodZmodDef_20
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [h_step_hyp_3686, min_eq_left has_deriv_eq_lem_62]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have h_le_hyp_14222 : sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have artin_galois_exists_of_submodule_matrix_lem : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal h_step_hyp_36690), Real.coe_toNNReal _ hlo.le]
    rw [artin_galois_exists_of_submodule_matrix_lem, NNReal.coe_div, NNReal.coe_sub h_le_hyp_14222, hG, hsum]
    norm_num
    have h_log_le_hyp_1098 : lo * μ ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    nlinarith

private theorem measurable_eq_lem_132 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1

private theorem integrable_measurable_integral_eq_lem {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ)) (zmodDef_38 p) := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have hm : Measurable fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) := (hf.indicator measurable_eq_lem_132).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem integrable_eq_of_measurable_lem_18 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) (zmodDef_38 p) := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have hm : Measurable fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ :=
    ((hf.indicator measurable_eq_lem_132).coe_nnreal_real).mul ((hg.indicator measurable_eq_lem_132).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hB]
  have h2 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurable_eq_of_zmod_lem (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m) := by
  unfold sumZmodZmodDef_20
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem measurable_sum_mem_lem_4 (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurable_eq_of_zmod_lem (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem combinatorics_graph_le_lem_858 (matrix_linear_mem_lem_2736 : ∀ m, Measurable (a m)) (matrix_eq_lem_588 : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {MatrixLinearNs540 lo hi : ℝ} (val_fld_3706 : ∀ m μ, (a m μ : ℝ) ≤ MatrixLinearNs540) (hca : ∀ m μ, c m μ ≤ a m μ)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (m : ℕ) :
    N.card * lo * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) - MatrixLinearNs540 ^ 2 * Real.log p ≤
      lo * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) m)) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have schemes_curves_mem_lem_272 : 1 ≤ N.card := by omega
  have h_le_hyp_5810 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := (NNReal.coe_nonneg _).trans (val_fld_3706 0 0)
  have hG : ∀ μ, (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * MatrixLinearNs540 := fun μ => by
    refine (card_le_lem_1184 schemes_curves_mem_lem_272 m μ).trans (mul_le_mul_of_nonneg_left ?_ h_le_hyp_5810)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [val_fld_3706 m μ]
  have hS : ∀ μ, (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * MatrixLinearNs540) := fun μ => by
    unfold primeSumZmodDef_8
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * MatrixLinearNs540) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := val_fld_3706 m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * MatrixLinearNs540) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have h_le_hyp_5492 : Measurable (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) m) :=
    (measurable_sum_mem_lem_4 (N := N) matrix_linear_mem_lem_2736 matrix_eq_lem_588 m).indicator measurable_eq_lem_132
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have core_arithmetic_le_lem_4728 := integrable_measurable_integral_eq_lem (p := p) (matrix_linear_mem_lem_2736 m) (val_fld_3706 m)
  have core_arithmetic_le_lem_2850 := integrable_measurable_integral_eq_lem (p := p) h_le_hyp_5492 hS
  have core_arithmetic_le_lem_3670 := integrable_eq_of_measurable_lem_18 (p := p) (measurable_eq_of_zmod_lem (N := N) matrix_linear_mem_lem_2736 matrix_eq_lem_588 m) hmM hG hM
  have hconst : ∫ _μ, MatrixLinearNs540 ^ 2 ∂zmodDef_38 p = MatrixLinearNs540 ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228]
    ring
  unfold primeIntegralPrimeDef_2 primeIntegralPrimeDef
  calc N.card * lo * ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) ∂zmodDef_38 p - MatrixLinearNs540 ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) - MatrixLinearNs540 ^ 2) ∂zmodDef_38 p := by
        rw [integral_sub (core_arithmetic_le_lem_4728.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂zmodDef_38 p := by
        refine integral_mono ((core_arithmetic_le_lem_4728.const_mul _).sub (integrable_const _)) ((core_arithmetic_le_lem_2850.const_mul _).add core_arithmetic_le_lem_3670) fun μ => ?_
        by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
        · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
          exact combinatorics_graph_le_lem_2556 hk m μ (val_fld_3706 m μ) (hca m μ) (val_fld_2332 m μ) hlo hlh hhi
        · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg MatrixLinearNs540]
    _ = _ := by rw [integral_add (core_arithmetic_le_lem_2850.const_mul _) core_arithmetic_le_lem_3670, integral_const_mul]

private theorem convex_measure_le_of_measurable_lem_58 {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) ≤ B * Real.log p := by
  have := AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_138 (p := p)
  have hc : ∫ _μ, B ∂zmodDef_38 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, AnalyticZeroFree.ConvexMeasureNs60.log_eq_lem_228]
    ring
  unfold primeIntegralPrimeDef_2
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hf μ
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hB]

theorem card_le_of_log_lem_4 {n : ℕ} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {T MatrixLinearNs540 lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (val_fld_3706 : ∀ m μ, (a m μ : ℝ) ≤ MatrixLinearNs540)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (val_fld_2332 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) :
    N.card * lo * mass_2 p n a - 10 * MatrixLinearNs540 ^ 2 * T ≤
      (lo.toNNReal : ℝ) * mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have schemes_curves_mem_lem_272 : 1 ≤ N.card := by omega
  have h_le_hyp_5810 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_le_hyp_5542 : 0 ≤ MatrixLinearNs540 := (NNReal.coe_nonneg _).trans (val_fld_3706 0 0)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    combinatorics_graph_le_lem_858 (N := N) (p := p) ha.1 hc.1 hk val_fld_3706 hca val_fld_2332 hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h_sum_hyp_258 : mass_2 p n a = ∑ i ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := rfl
  have h_step_hyp_59134 : mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) i)) := rfl
  have val_fld_5668 : (n : ℝ) * (MatrixLinearNs540 ^ 2 * Real.log p) ≤ MatrixLinearNs540 ^ 2 * T := by nlinarith [sq_nonneg MatrixLinearNs540]
  have h_le_hyp_15442 : IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) ≤ N.card * MatrixLinearNs540 * T := by
    unfold IsCardSumPrimeEqZeroPred
    calc ∑ m ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_20 N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * MatrixLinearNs540 * Real.log p := Finset.sum_le_sum fun m _ =>
          convex_measure_le_of_measurable_lem_58 (by positivity) fun μ => (card_le_lem_1184 schemes_curves_mem_lem_272 m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [val_fld_3706 m μ])
      _ = N.card * MatrixLinearNs540 * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * MatrixLinearNs540 * T := by gcongr
  have hL2 : 3 * lo * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * MatrixLinearNs540 ^ 2 * T := by
    have core_arithmetic_eq_lem_1694 : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ core_arithmetic_eq_lem_1694]
    have h1 : 3 * lo * IsCardSumPrimeEqZeroPred p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * MatrixLinearNs540 * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * MatrixLinearNs540 * (N.card - 2) := by nlinarith
    have h_le_hyp_9770 : 0 ≤ MatrixLinearNs540 * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N (fun _ => a) (fun _ => c) x)) =
      lo * mass_2 p n (primeSumZmodDef_8 N (fun _ => a) fun _ => c) := by rw [h_step_hyp_59134, Finset.mul_sum]
  rw [hC, ← h_sum_hyp_258] at hsum
  linarith

end AnalyticZeroFree.ConvexMeasureNs1320
