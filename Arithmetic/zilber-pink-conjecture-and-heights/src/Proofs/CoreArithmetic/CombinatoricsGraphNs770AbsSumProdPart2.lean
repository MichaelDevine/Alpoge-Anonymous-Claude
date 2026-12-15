module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs770CombinatoricsGraphPred6Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

abbrev IsAbsSumProdLePred (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem abs_sum_le_of_prod_lem {M : ℝ} (prop_fld_1538 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, CoreArithmeticNs1458 s τ r i) →
      ∑ i ∈ U, ∏ k, IsAbsSumProdLePred s (r k) (i k) ≤ M)
    (a : Fin n → AbsStruct24 ρ κ I j) (W : Finset (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(coreArithmeticDef_476 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, coreArithmeticDef_476 s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (CoreArithmeticNs1458 s τ r)).image (wittSubspaceDef_20 s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, coeff_ne_zero_of_val_lem⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := core_arithmetic_exists_lem_582 (Rat.cast_ne_zero.1 (abs_ne_zero.1 coeff_ne_zero_of_val_lem))
      obtain ⟨rfl, rfl⟩ := combinatorics_graph_eq_lem_3680 ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (combinatorics_graph_eq_lem_3702 (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.prod_eq_lem_172]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact prop_fld_1538

theorem log_exp_card_exists_lem_2 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), CoreArithmeticNs1458 s τ r₀ i₀ ∧ ∀ (a : Fin n → AbsStruct24 ρ κ I j)
      (W : Finset (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(coreArithmeticDef_476 s I E j n τ x : ℝ)| ≤
        Real.exp (IsLogSumLtPred (IsAbsSumProdLePred s) n (coreArithmeticDef_2378 r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := core_arithmetic_exists_lem_798 h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => CoreArithmeticNs1458 s τ p.1 p.2).exists_max_image
      (fun p => IsLogSumLtPred (IsAbsSumProdLePred s) n (coreArithmeticDef_2378 p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    abs_sum_le_of_prod_lem (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (card_sum_le_lem_104 r U (fun i => ∏ k, IsAbsSumProdLePred s (r k) (i k))
    (Real.exp_nonneg (IsLogSumLtPred (IsAbsSumProdLePred s) n (coreArithmeticDef_2378 r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (exp_sum_prod_le_lem (IsAbsSumProdLePred s) hn r (coreArithmeticDef_2378 r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (IsLogSumLtPred _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
