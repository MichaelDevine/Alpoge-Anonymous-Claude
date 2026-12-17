module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetSumNs13
open Finset
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem sum_eq_lem_496 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (E : Ω₁ × Ω₂ → Prop) :
    (μ₁.aux_decl_100 μ₂).aux_sym_10912 E = ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.aux_sym_10912 fun ω₁ => E (ω₁, ω₂) := by
  unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_100
  simp only
  rw [sum_filter, sum_product_right]
  refine sum_congr rfl fun ω₂ _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun ω₁ _ => ?_
  split_ifs <;> ring

theorem aux_le_lem_1663 (μ₁ : aux_sym_4778 Ω₁) (μ₂ : aux_sym_4778 Ω₂) (h₂ : μ₂.sumDef_69) (E : Ω₁ × Ω₂ → Prop) {κ : ℝ}
    (h : κ ≤ (μ₁.aux_decl_100 μ₂).aux_sym_10912 E) : ∃ ω₂ ∈ μ₂.supp, κ ≤ μ₁.aux_sym_10912 fun ω₁ => E (ω₁, ω₂) := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  rw [sum_eq_lem_496] at h
  have hsum : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.aux_sym_10912 fun ω₁ => E (ω₁, ω₂)) - κ) = 0 := by
    refine le_antisymm ?_ ?_
    · exact sum_nonpos fun ω₂ hω₂ => mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [aux_sym_8036 ω₂ hω₂])
    · have : ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * ((μ₁.aux_sym_10912 fun ω₁ => E (ω₁, ω₂)) - κ) =
          (∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ * μ₁.aux_sym_10912 fun ω₁ => E (ω₁, ω₂)) - κ * ∑ ω₂ ∈ μ₂.supp, μ₂.w ω₂ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, h₂.2]
      linarith
  have aux_sym_6647 := (sum_eq_zero_iff_of_nonpos fun ω₂ hω₂ =>
    mul_nonpos_of_nonneg_of_nonpos (h₂.1 ω₂) (by linarith [aux_sym_8036 ω₂ hω₂])).1 hsum
  have hw : ∀ ω₂ ∈ μ₂.supp, μ₂.w ω₂ = 0 := fun ω₂ hω₂ => by
    rcases mul_eq_zero.1 (aux_sym_6647 ω₂ hω₂) with h0 | h0
    · exact h0
    · linarith [aux_sym_8036 ω₂ hω₂]
  have := h₂.2
  rw [sum_eq_zero hw] at this
  norm_num at this

end AuxNs3019.AuxNs6261.FinsetSumNs13
