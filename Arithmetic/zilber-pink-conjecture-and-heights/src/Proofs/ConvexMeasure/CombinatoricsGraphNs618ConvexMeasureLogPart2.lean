module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Zmod344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureInj

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_prop_of_log_lem_84 (hW : IsConvexMeasureIffPred8) {n : ℕ} {T MatrixLinearNs540 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, ConvexMeasureNs1910 n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ MatrixLinearNs540)
    (hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (val_fld_2332 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.finrankSubmoduleLogDef p n ((Function.update (Function.update A α (A α - Cone.IsCardLePred66 k (A α) (A γ))) γ
        (A γ + Cone.IsCardLePred66 k (A α) (A γ))) β) (A β)) ≤ 2 * MatrixLinearNs540 * T := by
  set s := Cone.IsCardLePred66 k (A α) (A γ) with h_step_hyp_21154
  set A' := Function.update (Function.update A α (A α - s)) γ (A γ + s) with h_step_hyp_29980
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_lt_hyp_202 : 0 < hi := lt_of_lt_of_le hlo hlh
  have val_fld_3706 : 0 < MatrixLinearNs540 := lt_of_lt_of_le h_lt_hyp_202 hhi
  set cc : ℝ := hi / (k : ℝ) ^ 2 with h_step_hyp_62328
  have h_step_hyp_42596 : 0 ≤ cc := div_nonneg h_lt_hyp_202.le (sq_nonneg _)
  have matrix_linear_exists_lem_288 : ∀ i μ, (s i μ : ℝ) ≠ 0 → lo ≤ μ ∧ μ ≤ hi ∧ (s i μ : ℝ) = μ / k := by
    intro i μ h
    have coeff_ne_zero_of_val_lem : A α i μ ≠ A γ i μ := by
      intro he; apply h; simp [h_step_hyp_21154, Cone.IsCardLePred66, he]
    have hg : (A α i μ : ℝ) - A γ i μ ≠ 0 := sub_ne_zero.mpr (NNReal.coe_injective.ne coeff_ne_zero_of_val_lem)
    obtain ⟨⟨h1, h2⟩, -, -⟩ := val_fld_2332 i μ hg
    refine ⟨h1, h2, ?_⟩
    simp only [h_step_hyp_21154, Cone.IsCardLePred66, if_neg coeff_ne_zero_of_val_lem, NNReal.coe_div,
      Real.coe_toNNReal _ (hlo.le.trans h1), NNReal.coe_natCast]
  have hw : ∀ i μ (x : ℝ), 0 ≤ x → x ≤ s i μ → μ⁻¹ * x ^ 2 ≤ (Set.Icc lo hi).indicator (fun _ => cc) μ := by
    intro i μ x hx0 hxs
    by_cases h : (s i μ : ℝ) = 0
    · have hx : x = 0 := le_antisymm (h ▸ hxs) hx0
      rw [hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => h_step_hyp_42596) μ
    · obtain ⟨h1, h2, h3⟩ := matrix_linear_exists_lem_288 i μ h
      have hμ : 0 < μ := hlo.trans_le h1
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, h2⟩)]
      have hxk : x ≤ μ / k := h3 ▸ hxs
      calc μ⁻¹ * x ^ 2 ≤ μ⁻¹ * (μ / k) ^ 2 := by gcongr
        _ = μ / (k : ℝ) ^ 2 := by field_simp
        _ ≤ cc := by rw [h_step_hyp_62328]; gcongr
  have hconv : ∀ g : ℝ → ℝ, ∫ μ, g μ ∂zmodDef_38 p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
    intro g
    have hm : zmodDef_38 p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
        (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
    rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
      (measurable_real_toNNReal.comp measurable_inv)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (zero_le_one.trans hμ.1))]
  set J : ℝ := ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc lo hi).indicator (fun _ => cc) μ with h_step_hyp_5574
  have hD : ∀ (f g : ℝ → ℝ≥0) (i : ℕ), (∀ μ, |(f μ : ℝ) - g μ| ≤ s i μ) → PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4 p f g ≤ J := by
    intro f g i hfg
    show ∫ μ, ((f μ : ℝ) - g μ) ^ 2 ∂zmodDef_38 p ≤ J
    rw [hconv, h_step_hyp_5574]
    refine MeasureTheory.integral_mono_of_nonneg ?_
      ((MeasureTheory.integrable_const cc).indicator measurableSet_Icc) ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with μ hμ
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hμ.1)) (sq_nonneg _)
    · filter_upwards with μ
      rw [← sq_abs]
      exact hw i μ _ (abs_nonneg _) (hfg μ)
  have matrix_eq_zero_lem_168 : J ≤ hi ^ 2 / (k : ℝ) ^ 2 := by
    rw [h_step_hyp_5574, MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
    calc MeasureTheory.volume.real (Set.Icc lo hi ∩ Set.Ico 1 (p : ℝ)) * cc ≤ (hi - lo) * cc := by
          gcongr
          calc _ ≤ MeasureTheory.volume.real (Set.Icc lo hi) := MeasureTheory.measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
            _ = hi - lo := Real.volume_real_Icc_of_le hlh
      _ ≤ hi * cc := by gcongr; linarith
      _ = hi ^ 2 / (k : ℝ) ^ 2 := by rw [h_step_hyp_62328]; ring
  have h_step_hyp_25556 : A' γ = A γ + s := by rw [h_step_hyp_29980, Function.update_self]
  have h_step_hyp_12412 : A' α = A α - s := by rw [h_step_hyp_29980, Function.update_of_ne hαγ, Function.update_self]
  have h_ne_hyp_376 : ∀ β, β ≠ α → β ≠ γ → A' β = A β := by
    intro β hβα h_ne_hyp_96; rw [h_step_hyp_29980, Function.update_of_ne h_ne_hyp_96, Function.update_of_ne hβα]
  have h_abs_hyp_148 : ∀ i μ, |(AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A α - s) i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A α i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply]
      have h1 : ((A α i μ - s i μ : ℝ≥0) : ℝ) ≤ A α i μ := NNReal.coe_le_coe.mpr tsub_le_self
      have h2 : (A α i μ : ℝ) ≤ ((A α i μ - s i μ : ℝ≥0) : ℝ) + s i μ := by exact_mod_cast le_tsub_add
      exact abs_le.mpr ⟨by linarith, by linarith [NNReal.coe_nonneg (s i μ)]⟩
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have h_abs_hyp_30 : ∀ i μ, |(AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((A γ + s) i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A γ i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.add_apply]
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have hsum : ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (A β) ≤ 2 * (n * J) := by
    calc ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (A β)
        ≤ ∑ β, ((if β = α then (n : ℝ) * J else 0) + (if β = γ then (n : ℝ) * J else 0)) := by
          refine Finset.sum_le_sum fun β _ => ?_
          by_cases h_ne_hyp_96 : β = γ
          · rw [h_ne_hyp_96, if_neg (Ne.symm hαγ), if_pos rfl, zero_add, h_step_hyp_25556]
            calc Cone.finrankSubmoduleLogDef p n (A γ + s) (A γ) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (h_abs_hyp_30 i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          by_cases hβα : β = α
          · rw [hβα, if_pos rfl, if_neg hαγ, add_zero, h_step_hyp_12412]
            calc Cone.finrankSubmoduleLogDef p n (A α - s) (A α) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (h_abs_hyp_148 i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [if_neg hβα, if_neg h_ne_hyp_96, add_zero, h_ne_hyp_376 β hβα h_ne_hyp_96]
            exact le_of_eq (by simp [Cone.finrankSubmoduleLogDef, PlacedTensorLiouville.MatrixLinearNs1650.primeIntegralPrimeDef_4])
      _ = 2 * (n * J) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_log_le_hyp_966 : 1 / 2 ≤ Real.log p :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hp2)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (n : ℝ) ≤ 2 * T ^ 2 := by nlinarith
  have hX : 0 ≤ 2 * MatrixLinearNs540 * T / k := div_nonneg (by nlinarith) core_arithmetic_exists_lem_758.le
  have hfin : ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (A β) ≤ (2 * MatrixLinearNs540 * T / k) ^ 2 := by
    have h_eq_hyp_6446 : hi ^ 2 ≤ MatrixLinearNs540 ^ 2 := pow_le_pow_left₀ h_lt_hyp_202.le hhi 2
    have hnB : 2 * (n : ℝ) * MatrixLinearNs540 ^ 2 ≤ 2 ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg MatrixLinearNs540); nlinarith
    calc ∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (A β) ≤ 2 * (n * J) := hsum
      _ ≤ 2 * (n * (hi ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ ≤ 2 * (n * (MatrixLinearNs540 ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ = (2 * (n : ℝ) * MatrixLinearNs540 ^ 2) / (k : ℝ) ^ 2 := by ring
      _ ≤ (2 ^ 2 * MatrixLinearNs540 ^ 2 * T ^ 2) / (k : ℝ) ^ 2 := by gcongr
      _ = (2 * MatrixLinearNs540 * T / k) ^ 2 := by rw [div_pow]; ring
  calc (k : ℝ) * √(∑ β, Cone.finrankSubmoduleLogDef p n (A' β) (A β)) ≤ k * √((2 * MatrixLinearNs540 * T / k) ^ 2) := by gcongr
    _ = k * (2 * MatrixLinearNs540 * T / k) := by rw [Real.sqrt_sq hX]
    _ = 2 * MatrixLinearNs540 * T := by field_simp

end AnalyticZeroFree
