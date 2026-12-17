module
public import Proofs.Measure.MeasurableMeasurePrime12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem eq_zero_of_nnreal_lem_60 (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : ∀ i, μ ∉ U i) : nnrealSumDef_14 U γ m μ = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [aux_sym_9676, Set.indicator_of_notMem (hμ i)]

omit [Fact p.Prime] in
theorem eq_of_nnreal_lem_514 (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {i : ι} {μ : ℝ}
    (hμ : μ ∈ U i) : nnrealSumDef_14 U γ m μ = γ m i * μ.toNNReal := by
  unfold nnrealSumDef_14
  rw [Finset.sum_eq_single i]
  · simp [aux_sym_9676, Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ U j := fun h => Set.disjoint_left.1 (aux_sym_6465 hj) h hμ
    simp [aux_sym_9676, Set.indicator_of_notMem this]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [Fact p.Prime] in
theorem aux_le_lem_10612 {m : ℕ} (hm : m < n) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) (hpos : 0 < μ) :
    auxDef_11240 n U A C m i * μ.toNNReal ≤ A m μ - C m μ := by
  unfold auxDef_11240
  rw [if_pos hm]
  have h := ciInf_le (OrderBot.bddBelow (Set.range fun μ : U i => (A m μ - C m μ) / (μ : ℝ).toNNReal))
    (⟨μ, hμ⟩ : U i)
  have aux_sym_8036 : μ.toNNReal ≠ 0 := by simpa using hpos
  calc (⨅ μ : U i, (A m μ - C m μ) / (μ : ℝ).toNNReal) * μ.toNNReal
      ≤ (A m μ - C m μ) / μ.toNNReal * μ.toNNReal := mul_le_mul_of_nonneg_right h zero_le
    _ = A m μ - C m μ := div_mul_cancel₀ _ aux_sym_8036

omit [Fact p.Prime] in
theorem finset_lt_lem_15 (n j : ℕ) : (Finset.range n).filter (j < ·) = Finset.Ico (j + 1) n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

omit [Fact p.Prime] in
theorem aux_le_lem_1602 (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (m : ℕ) (μ : ℝ) :
    nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ A m μ - C m μ := by
  by_cases hμ : ∃ i, μ ∈ U i
  · obtain ⟨i, hi⟩ := hμ
    rw [eq_of_nnreal_lem_514 aux_sym_6465 _ _ hi]
    by_cases hm : m < n
    · exact aux_le_lem_10612 hm hi (hpos i μ hi)
    · simp [auxDef_11240, hm]
  · push_neg at hμ
    rw [eq_zero_of_nnreal_lem_60 _ _ hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem aux_le_lem_8554 (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = aux_decl_165 p) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    ∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ C j μ := by
  by_cases h_step_41930 : μ ∈ aux_decl_165 p
  · rw [finset_lt_lem_15]
    induction h : n - j using Nat.strong_induction_on generalizing j with
    | _ k ih =>
      by_cases hj : j + 1 < n
      · rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        have h1 := ih (n - (j + 1)) (by omega) (j + 1) rfl
        have h2 := aux_le_lem_1602 (A := A) (C := C) (n := n) aux_sym_6465 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_step_41930).1
        have h4 := (hAC j μ h_step_41930).2
        calc nnrealSumDef_14 U (auxDef_11240 n U A C) (j + 1) μ + ∑ m ∈ Finset.Ico (j + 1 + 1) n, nnrealSumDef_14 U (auxDef_11240 n U A C) m μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 h1
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
        exact zero_le
  · have hμ : ∀ i, μ ∉ U i := fun i hi => h_step_41930 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
    rw [Finset.sum_eq_zero fun m _ => eq_zero_of_nnreal_lem_60 _ m hμ]
    exact zero_le

omit [Fact p.Prime] in
theorem eq_of_i_union_lem (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ)
    (hUc : (⋃ i, U i) = aux_decl_165 p) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (j : ℕ) (μ : ℝ) :
    nnrealFinsetSumDef n U (auxDef_11240 n U A C) (nnrealFinsetSumDef_3 n U A C) j μ = C j μ :=
  tsub_add_cancel_of_le (aux_le_lem_8554 aux_sym_6465 hpos hUc hAC j μ)

omit [Fact p.Prime] in
theorem measurable_of_nnreal_lem_7 (h_step_14736 : ∀ i, MeasurableSet (U i)) (γ : ℕ → ι → ℝ≥0) (m : ℕ) :
    Measurable (nnrealSumDef_14 U γ m) := by
  unfold nnrealSumDef_14
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (Measurable.indicator measurable_real_toNNReal (h_step_14736 i))

omit [Fact p.Prime] in
theorem of_measurable_i_union_lem (hC : AuxNs5949 n C) (h_step_14736 : ∀ i, MeasurableSet (U i))
    (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = aux_decl_165 p)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) : AuxNs5949 n (nnrealFinsetSumDef_3 n U A C) := by
  obtain ⟨aux_sym_10051, ⟨B, hB⟩, h_step_43722, h_step_30659⟩ := hC
  refine ⟨fun j => (aux_sym_10051 j).sub (Finset.measurable_sum _ fun m _ => measurable_of_nnreal_lem_7 h_step_14736 _ m),
    ⟨B, fun j μ => tsub_le_self.trans (hB j μ)⟩, fun j μ => ?_, fun j hj => ?_⟩
  · by_cases h_step_41930 : μ ∈ aux_decl_165 p
    · by_cases hj : j + 1 < n
      · unfold nnrealFinsetSumDef_3
        rw [finset_lt_lem_15 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← finset_lt_lem_15 n (j + 1)]
        have hS := aux_le_lem_8554 (n := n) aux_sym_6465 hpos hUc hAC (j + 1) μ
        have h_step_16336 := aux_le_lem_8554 (n := n) aux_sym_6465 hpos hUc hAC j μ
        rw [finset_lt_lem_15 n j, Finset.sum_eq_sum_Ico_succ_bot hj, ← finset_lt_lem_15 n (j + 1)] at h_step_16336
        have h2 := aux_le_lem_1602 (A := A) (C := C) (n := n) aux_sym_6465 hpos (j + 1) μ
        have h3 := (hAC (j + 1) μ h_step_41930).1
        have h4 := (hAC j μ h_step_41930).2
        rw [le_tsub_iff_right h_step_16336, ← add_assoc, add_comm (C (j + 1) μ - _) _, add_assoc,
          tsub_add_cancel_of_le hS]
        calc nnrealSumDef_14 U (auxDef_11240 n U A C) (j + 1) μ + C (j + 1) μ
            ≤ (A (j + 1) μ - C (j + 1) μ) + C (j + 1) μ := add_le_add h2 le_rfl
          _ = A (j + 1) μ := tsub_add_cancel_of_le h3
          _ ≤ C j μ := h4
      · unfold nnrealFinsetSumDef_3
        rw [h_step_30659 (j + 1) (by omega)]
        simp
    · have hμ : ∀ i, μ ∉ U i := fun i hi => h_step_41930 (hUc ▸ Set.mem_iUnion.2 ⟨i, hi⟩)
      unfold nnrealFinsetSumDef_3
      simp only [eq_zero_of_nnreal_lem_60 _ _ hμ, Finset.sum_const_zero, tsub_zero]
      exact h_step_43722 j μ
  · funext μ
    unfold nnrealFinsetSumDef_3
    rw [h_step_30659 j hj]
    simp

end aux_sym_9833.Cone.AuxNs2527
