module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableDisjointAbs

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem prime_disjoint_eq_zero_lem (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : sumDef_426 U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [artinGaloisDef_1432, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem convex_measure_eq_of_disjoint_lem_76 (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : sumDef_426 U γ m μ = γ m i * μ.toNNReal := by
  unfold sumDef_426
  rw [Finset.sum_eq_single i]
  · simp [artinGaloisDef_1432, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (prop_fld_1338 hj) h hμ
    simp [artinGaloisDef_1432, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem convex_measure_le_lem_4332 {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    matrixLinearDef_1294 n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold matrixLinearDef_1294
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have coeff_ne_zero_of_val_lem : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ coeff_ne_zero_of_val_lem

omit [Fact p.Prime] in
theorem prime_disjoint_le_lem (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem convex_measure_le_of_disjoint_lem_4 (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [convex_measure_eq_of_disjoint_lem_76 prop_fld_1338 _ _ hi]
    by_cases hm : m < n
    · exact convex_measure_le_lem_4332 hm hi (hpos i μ hi)
    · simp [matrixLinearDef_1294, hm]
  · push_neg at hμ
    rw [prime_disjoint_eq_zero_lem _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem integral_le_lem_122 (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = matrix_linear_eq_lem_80 p) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ C j μ := by
  by_cases h_step_hyp_47430 : μ ∈ matrix_linear_eq_lem_80 p
  · rw [prime_disjoint_le_lem]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := convex_measure_le_of_disjoint_lem_4 (A := A) (C := C) (n := n) prop_fld_1338 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_step_hyp_47430).1
        have h4 := (hAC j μ h_step_hyp_47430).2
        calc sumDef_426 U (matrixLinearDef_1294 n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, sumDef_426 U (matrixLinearDef_1294 n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => h_step_hyp_47430 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => prime_disjoint_eq_zero_lem _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem convex_measure_eq_of_disjoint_lem_50 (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = matrix_linear_eq_lem_80 p) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    IsMeasurableCardSumEqZeroPred n U (matrixLinearDef_1294 n U A C) (IsSumLtPred20 n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (integral_le_lem_122 prop_fld_1338 hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurable_prop_lem_38 (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (sumDef_426 U γ m) := by
  unfold sumDef_426
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (h_step_hyp_16730 i))

omit [Fact p.Prime] in
theorem convex_measure_prop_of_measurable_disjoint_lem_2 (hC : ConvexMeasureNs1910 n C) (h_step_hyp_16730 : ∀ i, MeasurableSet (U i))
    (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = matrix_linear_eq_lem_80 p)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : ConvexMeasureNs1910 n (IsSumLtPred20 n U A C) := by
  obtain ⟨prop_fld_2190, ⟨B, hB⟩, h_mem_hyp_3354, h_eq_hyp_5310⟩ := hC
  refine ⟨fun j => (prop_fld_2190 j).sub (Finset.measurable_sum _ fun m _ => measurable_prop_lem_38 h_step_hyp_16730 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases h_step_hyp_47430 : μ ∈ matrix_linear_eq_lem_80 p
    · by_cases hj : j + 1 < n
      · unfold IsSumLtPred20
        rw [prime_disjoint_le_lem n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← prime_disjoint_le_lem n (j + 1)]
        have hS := integral_le_lem_122 (n := n) prop_fld_1338 hpos hUc hAC (j + 1) μ
        have h_le_hyp_4488 := integral_le_lem_122 (n := n) prop_fld_1338 hpos hUc hAC j μ
        rw [prime_disjoint_le_lem n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← prime_disjoint_le_lem n (j + 1)] at h_le_hyp_4488
        have h2 := convex_measure_le_of_disjoint_lem_4 (A := A) (C := C) (n := n) prop_fld_1338 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_step_hyp_47430).1
        have h4 := (hAC j μ h_step_hyp_47430).2
        rw [le_tsub_iff_right h_le_hyp_4488, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc sumDef_426 U (matrixLinearDef_1294 n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold IsSumLtPred20
        rw [h_eq_hyp_5310 (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => h_step_hyp_47430 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold IsSumLtPred20
      simp only [prime_disjoint_eq_zero_lem _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact h_mem_hyp_3354 j μ
  · funext μ
    unfold IsSumLtPred20
    rw [h_eq_hyp_5310 j hj]
    simp

end AnalyticZeroFree.Cone.ConvexMeasureNs794
