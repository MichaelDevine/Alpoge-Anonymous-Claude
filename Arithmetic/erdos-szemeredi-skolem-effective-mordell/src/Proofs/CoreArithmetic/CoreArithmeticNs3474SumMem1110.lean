module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs3474
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem sum_mem_lem_1110 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.normDef_24 fun ω₁ => E (ω₁, ω₂) := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.sum_prod_mem_of_mvpoly_poly_lem
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem core_arithmetic_exists_lem_228 (μ₁ : CoreArithmeticNs1810 Ω₁) (μ₂ : CoreArithmeticNs1810 Ω₂) (h₂ : μ₂.IsSumLePred20) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.sum_prod_mem_of_mvpoly_poly_lem μ₂).normDef_24 E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.normDef_24 fun ω₁ => E (ω₁, ω₂) := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  rw [sum_mem_lem_1110] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.normDef_24 fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [coeff_ne_zero_of_val_lem ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.normDef_24 fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.normDef_24 fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have witt_subspace_eq_zero_lem_174 := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [coeff_ne_zero_of_val_lem ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (witt_subspace_eq_zero_lem_174 ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [coeff_ne_zero_of_val_lem ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end Corollaries.SumProduct.CoreArithmeticNs3474
