module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs770CombinatoricsGraphPred6

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset matrixDef_658} {E : Finset ℝ} {j n : ℕ}
  {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {τ : CombinatoricsGraphStruct42 E → κ ⊕ ρ → ℕ}

abbrev IsAbsSumProdLePred (s : WittSubspaceNs1120 matrixDef_658 ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem abs_sum_le_of_prod_lem {M : ℝ} (prop_fld_1538 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, CoreArithmeticNs1458 s τ r i) → ∑ i ∈ U, ∏ k, IsAbsSumProdLePred s (r k) (i k) ≤ M)
    (a : Fin n → AbsStruct24 ρ κ I j) (W : Finset (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(coreArithmeticDef_476 s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, coreArithmeticDef_476 s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, coeff_ne_zero_of_val_lem⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := core_arithmetic_exists_lem_582 coeff_ne_zero_of_val_lem
  let U : Finset (Fin n → κ) := {i | CoreArithmeticNs1458 s τ r i}
  have hU (i) (hi : i ∈ U) : CoreArithmeticNs1458 s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(coreArithmeticDef_476 s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => wittSubspaceDef_20 s E r i ω, |(coreArithmeticDef_476 s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := core_arithmetic_exists_lem_582 (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := combinatorics_graph_eq_lem_3680 ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, IsAbsSumProdLePred s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (combinatorics_graph_eq_lem_3702 (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).prod_eq_lem_172, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem log_exp_card_exists_lem_2 (hn : 0 < n) (h : coreArithmeticDef_476 s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), CoreArithmeticNs1458 s τ r₀ i₀ ∧ ∀ (a : Fin n → AbsStruct24 ρ κ I j)
      (W : Finset (CombinatoricsGraphStruct42 E → Fin n → AbsStruct24 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(coreArithmeticDef_476 s I E j n τ x : ℝ)| ≤
        Real.exp (IsLogSumLtPred (IsAbsSumProdLePred s) n (coreArithmeticDef_2378 r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := core_arithmetic_exists_lem_798 h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => CoreArithmeticNs1458 s τ p.1 p.2)
    (fun p => IsLogSumLtPred (IsAbsSumProdLePred s) n (coreArithmeticDef_2378 p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, abs_sum_le_of_prod_lem (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine card_sum_le_lem_104 r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (exp_sum_prod_le_lem (IsAbsSumProdLePred s) hn r (coreArithmeticDef_2378 r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
