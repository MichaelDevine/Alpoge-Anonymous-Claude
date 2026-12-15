module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardSumLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1982
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem sum_lt_lem_38 {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then artinGaloisDef_1432 V else if j = m then t • artinGaloisDef_1432 V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), sumDef_426 U γ m μ + t * sumDef_426 U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then sumDef_426 U γ m μ else 0) + (if i = m then t * sumDef_426 U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, sumDef_426]
    · by_cases h2 : i = m
      · subst h2
        simp [sumDef_426, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [sumDef_426, hγ i this]

theorem card_sum_mem_lem_2 (H : ZmodStruct54 N n a c U ω) (i : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (IsCardZmodZmodLtPred N n ω) q.1 q.2 • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsConvexMeasureLtPred24 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((zmodDef_288 N n a c U (IsCardZmodZmodLtPred N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (IsCardZmodZmodLtPred N n ω) m = 0 := fun m hm => by
    funext i'
    simp [IsCardZmodZmodLtPred, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    have hs := sum_lt_lem_38 (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => IsConvexMeasureLtPred24 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [IsConvexMeasureLtPred24])
    rw [hs]
    have hr := (card_sum_le_lem_28 H hμ i).2
    have h_le_hyp_15172 := card_eq_lem_420 H i hμ
    have h_step_hyp_40180 : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := card_le_lem_400 N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h_step_hyp_40180]
    have h_step_hyp_45300 : (1 - 2 * (N.card : ℝ)⁻¹) * (sumDef_426 U (IsCardZmodZmodLtPred N n ω) i μ : ℝ) = (sumZmodZmodDef_20 N (a - c) i μ : ℝ) := by
      rw [← card_eq_lem_332 N H.hk, ← NNReal.coe_mul, h_le_hyp_15172]
    rw [sum_mem_lem_310 H i hμ, hr]
    unfold IsSumEqZeroPred2
    push_cast
    linear_combination (-1 : ℝ) * h_step_hyp_45300
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

theorem card_sum_mem_lem_22 (H : ZmodStruct54 N n a c U ω) (i : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (IsCardZmodZmodLtPred N n ω) q.1 q.2 • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsZmodLtPred2 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((zmodDef_288 N n a c U (IsCardZmodZmodLtPred N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (IsCardZmodZmodLtPred N n ω) m = 0 := fun m hm => by
    funext i'
    simp [IsCardZmodZmodLtPred, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    have hs := sum_lt_lem_38 (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => IsZmodLtPred2 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [IsZmodLtPred2])
    rw [hs]
    have e := card_eq_lem_256 H hμ i
    unfold IsMeasurableCardSumEqZeroPred at e
    rw [← e]
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

theorem sum_mem_lem_542 (H : ZmodStruct54 N n a c U ω) (i : ℕ) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i) =
      ∑ v ∈ N, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a v i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [sum_mem_lem_310 H i hμ, sum_mem_lem_904 H i hμ]
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

end AnalyticZeroFree.Cone.ConvexMeasureNs1982
