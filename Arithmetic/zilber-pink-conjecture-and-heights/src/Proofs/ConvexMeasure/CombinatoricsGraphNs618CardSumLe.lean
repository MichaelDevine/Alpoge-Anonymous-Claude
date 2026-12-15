module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumZmodZmodPart2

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

theorem card_sum_le_lem_172 (H : ZmodStruct54 N n a c U ω) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (j : ℕ) :
    IsSumEqZeroPred2 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (sumZmodZmodDef_20 N (a - c) j μ : ℝ)) (fun j => (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ)) (j + 1) ≤ IsSumEqZeroPred2 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (sumZmodZmodDef_20 N (a - c) j μ : ℝ)) (fun j => (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ)) j ∧
      0 ≤ IsSumEqZeroPred2 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (sumZmodZmodDef_20 N (a - c) j μ : ℝ)) (fun j => (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ)) j := by
  have hμ1 := measurable_lt_lem_16 H.hW hμ
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast H.hk
  have h_le_hyp_15172 : ∀ j, (1 - 2 * (N.card : ℝ)⁻¹) * (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ) = sumZmodZmodDef_20 N (a - c) j μ := by
    intro j
    rw [← card_eq_lem_332 N H.hk, ← NNReal.coe_mul, card_eq_lem_420 H j hμ]
  have h_eq_hyp_9066 : ∀ j, (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
    intro j
    have hb := card_sum_le_of_zmod_lem N (a - c) j (by linarith : (0 : ℝ) < μ) H.hk
    have hs : ∑ v ∈ N, (((a - c) v j μ : ℝ≥0) : ℝ) = ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      show ((a v j μ - c v j μ : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_sub ((H.hac v j μ hμ).1)]
    rw [hs] at hb
    have e := h_le_hyp_15172 j
    have h_lt_hyp_660 : (0 : ℝ) < N.card := by linarith
    have e2 : (N.card : ℝ) * (sumZmodZmodDef_20 N (a - c) j μ : ℝ) = (N.card - 2) * (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ) := by
      rw [← e]
      field_simp
    rw [e2] at hb
    exact le_of_mul_le_mul_left hb (by linarith)
  have hz : ∀ j, n ≤ j → (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) = 0 ∧ (sumZmodZmodDef_20 N (a - c) j μ : ℝ) = 0 ∧
      (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ) = 0 := by
    intro j hj
    have ht : sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ = 0 := by
      simp [sumDef_426, IsCardZmodZmodLtPred, not_lt.2 hj]
    refine ⟨?_, ?_, by rw [ht]; rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      rw [(H.ha v).2.2.2 j hj, (H.hc v).2.2.2 j hj]
      simp
    · rw [← h_le_hyp_15172 j, ht]
      simp
  exact core_arithmetic_le_lem_6712 n (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => ∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) (fun j => (sumZmodZmodDef_20 N (a - c) j μ : ℝ)) (fun j => (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ)) h_le_hyp_15172 (fun j => NNReal.coe_nonneg _) h_eq_hyp_9066
    (sum_le_of_zmod_lem_48 N (fun v j => H.hac v j μ hμ)) hz j


theorem card_sum_le_lem_28 (H : ZmodStruct54 N n a c U ω) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (j : ℕ) :
    ((N.card : ℝ≥0)⁻¹ * sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U (IsCardZmodZmodLtPred N n ω) m μ) ≤ primeSumZmodDef_8 N a c j μ ∧
      ((zmodDef_288 N n a c U (IsCardZmodZmodLtPred N n ω)) j μ : ℝ) = IsSumEqZeroPred2 n (N.card : ℝ)⁻¹ (fun j => ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) (fun j => (sumZmodZmodDef_20 N (a - c) j μ : ℝ)) (fun j => (sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ : ℝ)) j := by
  have hr := (card_sum_le_lem_172 H hμ j).2
  unfold IsSumEqZeroPred2 at hr
  have hle : ((N.card : ℝ≥0)⁻¹ * sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ + ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U (IsCardZmodZmodLtPred N n ω) m μ) ≤ primeSumZmodDef_8 N a c j μ := by
    rw [← NNReal.coe_le_coe, sum_mem_lem_904 H j hμ]
    push_cast
    linarith
  refine ⟨hle, ?_⟩
  unfold zmodDef_288 IsSumEqZeroPred2
  rw [NNReal.coe_sub hle, sum_mem_lem_904 H j hμ]
  push_cast
  ring

theorem card_eq_lem_256 (H : ZmodStruct54 N n a c U ω) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (j : ℕ) :
    IsMeasurableCardSumEqZeroPred n U (IsCardZmodZmodLtPred N n ω) (zmodDef_288 N n a c U (IsCardZmodZmodLtPred N n ω)) j μ + (N.card : ℝ≥0)⁻¹ * sumDef_426 U (IsCardZmodZmodLtPred N n ω) j μ =
      primeSumZmodDef_8 N a c j μ := by
  have hle := (card_sum_le_lem_28 H hμ j).1
  unfold IsMeasurableCardSumEqZeroPred zmodDef_288
  rw [add_assoc, add_comm (∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U (IsCardZmodZmodLtPred N n ω) m μ),
    tsub_add_cancel_of_le hle]

theorem convex_measure_eq_zero_lem_474 (H : ZmodStruct54 N n a c U ω) {j : ℕ} (hj : n ≤ j) : primeSumZmodDef_8 N a c j = 0 := by
  funext μ
  have ha0 : ∀ v, a v j = 0 := fun v => (H.ha v).2.2.2 j hj
  have hc0 : ∀ v, c v j = 0 := fun v => (H.hc v).2.2.2 j hj
  simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, ha0, hc0]

theorem measurable_eq_lem_232 (H : ZmodStruct54 N n a c U ω) (j : ℕ) : Measurable (primeSumZmodDef_8 N a c j) := by
  have h_le_hyp_14552 : ∀ v, Measurable (a v j) := fun v => (H.ha v).1 j
  have h_lt_hyp_1426 : ∀ v, Measurable (c v j) := fun v => (H.hc v).1 j
  have h_le_hyp_6494 : ∀ v, Measurable fun μ => (((a - c) v j μ : ℝ≥0) : ℝ) :=
    fun v => ((h_le_hyp_14552 v).sub (h_lt_hyp_1426 v)).coe_nnreal_real
  have hg : Measurable (sumZmodZmodDef_20 N (a - c) j) := by
    unfold sumZmodZmodDef_20
    refine Measurable.real_toNNReal (Measurable.sub (Finset.measurable_sum _ fun v _ => ?_)
      (measurable_const.mul measurable_id))
    exact (measurable_const.mul ((h_le_hyp_6494 v).min measurable_id)).sub (h_le_hyp_6494 v)
  unfold primeSumZmodDef_8 AnalyticZeroFree.core_arithmetic_prop_lem_2
  refine Measurable.indicator ?_ (measurable_eq_lem_68 H.hW)
  exact ((Finset.measurable_sum _ fun v _ => (h_le_hyp_14552 v).add (h_lt_hyp_1426 v)).sub hg).div_const _

theorem measurable_prop_lem_66 {U : ι → Set ℝ} (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (sumDef_426 U γ m) := by
  unfold sumDef_426
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_real_toNNReal.indicator (h_step_hyp_16730 i))

theorem convex_measure_prop_of_measurable_lem_92 (H : ZmodStruct54 N n a c U ω) (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) :
    ConvexMeasureNs1910 n (zmodDef_288 N n a c U (IsCardZmodZmodLtPred N n ω)) := by
  classical
  choose MatrixLinearNs1932 h_step_hyp_42998 using fun v => (H.ha v).2.1
  choose MatrixLinearNs2072 hBc using fun v => (H.hc v).2.1
  refine ⟨fun j => ?_, ⟨∑ v ∈ N, (MatrixLinearNs1932 v + MatrixLinearNs2072 v), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold zmodDef_288
    exact (measurable_eq_lem_232 H j).sub ((measurable_const.mul (measurable_prop_lem_66 h_step_hyp_16730 _ j)).add
      (Finset.measurable_sum _ fun m _ => measurable_prop_lem_66 h_step_hyp_16730 _ m))
  · unfold zmodDef_288 primeSumZmodDef_8 AnalyticZeroFree.core_arithmetic_prop_lem_2
    refine tsub_le_self.trans ?_
    rw [Set.indicator_apply]
    split_ifs
    · refine (NNReal.half_le_self _).trans (tsub_le_self.trans (Finset.sum_le_sum fun v _ => ?_))
      exact add_le_add (h_step_hyp_42998 v j μ) (hBc v j μ)
    · exact bot_le
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [← NNReal.coe_le_coe, (card_sum_le_lem_28 H hμ (j + 1)).2, (card_sum_le_lem_28 H hμ j).2]
      exact (card_sum_le_lem_172 H hμ j).1
    · have : primeSumZmodDef_8 N a c (j + 1) μ = 0 := by
        simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
      simp [zmodDef_288, this]
  · funext μ
    simp [zmodDef_288, convex_measure_eq_zero_lem_474 H hj]

end AnalyticZeroFree.Cone.ConvexMeasureNs1982
