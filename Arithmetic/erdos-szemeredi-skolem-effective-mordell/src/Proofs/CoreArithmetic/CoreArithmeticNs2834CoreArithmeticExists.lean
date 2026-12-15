module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2834
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_step_hyp_16796 : Type}

theorem core_arithmetic_exists_lem_614 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_hyp_16796) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → h_step_hyp_16796 → Prop) : ∃ b₀ ∈ B, (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).normDef_24 (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).normDef_24 (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → h_step_hyp_16796 → Prop, (CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).normDef_24 (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [CoreArithmeticNs1810.normDef_24, CoreArithmeticNs1810.ncard_eq_lem, sum_filter, sum_product]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [key E, key fun a _ c => E a b₀ c]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b c then (1 : ℝ) else 0) = ∑ b ∈ B, g b := rfl
    _ ≤ ∑ b ∈ B, g b₀ := sum_le_sum fun b hb => hmax b hb
    _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, (if E a b₀ c then (1 : ℝ) else 0) := rfl

end Corollaries.SumProduct.CoreArithmeticNs2834
