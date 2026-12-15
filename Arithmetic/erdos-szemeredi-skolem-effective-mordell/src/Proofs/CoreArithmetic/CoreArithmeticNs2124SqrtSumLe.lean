module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2124
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem sqrt_sum_le_lem (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₁ : μ₁.IsSumLePred20) (h₂ : μ₂.IsSumLePred20) (i : Ω₁ → ℝ)
    (j : Ω₂ → ℝ) (hi : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω) (hj : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω)
    (E : Ω₁ × Ω₂ → Prop) :
    ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 E) * ((μ₁.sumDef_6 i + μ₂.sumDef_6 j) / 2) := by
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have matrixLinearDef_166 : μ₁.sumDef_6 i = ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 := by
    unfold CoreArithmeticNs1810.sumDef_6
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₁ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hi ω hω h)]
  have coreArithmeticDef_1900 : μ₂.sumDef_6 j = ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 := by
    unfold CoreArithmeticNs1810.sumDef_6
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₂ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hj ω hω h)]
  have hA : 0 ≤ ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₁ ω) (le_max_right _ _)
  have hB : 0 ≤ ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₂ ω) (le_max_right _ _)
  have h_abs_hyp_36 : ∀ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt (if E ω then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
    intro ω hω
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := Finset.mem_product.mp hω
    have h_eq_hyp_2932 : (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω = μ₁.w ω.1 * μ₂.w ω.2 := rfl
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte]
      rcases (hw₁ ω.1).eq_or_lt with h1 | h1
      · rw [h_eq_hyp_2932, ← h1]; simp
      rcases (hw₂ ω.2).eq_or_lt with h2 | h2
      · rw [h_eq_hyp_2932, ← h2]; simp
      have i0 := hi _ m1 h1
      have ideal_zmod_eventually_lem := hj _ log_sum_prod_exists_lem h2
      rw [max_eq_left i0, max_eq_left ideal_zmod_eventually_lem, h_eq_hyp_2932, ← Real.sqrt_mul (mul_pos h1 h2).le]
      have artin_galois_exists_of_submodule_matrix_lem : min (i ω.1) (j ω.2) ^ 2 ≤ i ω.1 * j ω.2 := by
        rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min i0 ideal_zmod_eventually_lem) i0
      have hsq : (μ₁.w ω.1 * μ₂.w ω.2 * min (i ω.1) (j ω.2)) ^ 2 ≤
          μ₁.w ω.1 * μ₂.w ω.2 * (μ₁.w ω.1 * i ω.1 * (μ₂.w ω.2 * j ω.2)) := by
        calc _ = (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * min (i ω.1) (j ω.2) ^ 2 := by ring
          _ ≤ (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * (i ω.1 * j ω.2) := by gcongr
          _ = _ := by ring
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    · simp [hE]
  have hAB : Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) * ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) ≤
      ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 := by
    rw [show ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 =
      Real.sqrt ((((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2) ^ 2)
      from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) -
      ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0)])
  calc _ ≤ ∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, Real.sqrt (if E ω then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := Finset.sum_le_sum h_abs_hyp_36
    _ ≤ Real.sqrt (∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, if E ω then (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).w ω else 0) *
        Real.sqrt (∑ ω ∈ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).supp, (μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
        refine Real.sum_sqrt_mul_sqrt_le _ (fun ω => ?_) (fun ω => ?_)
        · split_ifs
          · exact mul_nonneg (hw₁ _) (hw₂ _)
          · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hw₁ _) (le_max_right _ _)) (mul_nonneg (hw₂ _) (le_max_right _ _))
    _ = Real.sqrt ((μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 E) * Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) *
        ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) := by
        congr 2
        · rw [CoreArithmeticNs1810.normDef_24, Finset.sum_filter]
        · show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, _ = _
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        rw [matrixLinearDef_166, coreArithmeticDef_1900]
        exact mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg _)

end Corollaries.SumProduct.CoreArithmeticNs2124
