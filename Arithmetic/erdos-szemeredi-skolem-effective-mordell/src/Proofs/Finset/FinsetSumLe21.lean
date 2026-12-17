module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetSumNs10
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_step_14797 : Type}

theorem le_of_finset_lem_61 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_14797) (hB : B.Nonempty)
    (E : Ω₁ → Ω₂ → h_step_14797 → Prop) : ∃ b₀ ∈ B, (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_10912 (fun ω => E ω.1 ω.2.1 ω.2.2) ≤
      (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_10912 (fun ω => E ω.1 b₀ ω.2.2) := by
  set g : Ω₂ → ℝ := fun b => ∑ a ∈ A, ∑ c ∈ C, if E a b c then (1 : ℝ) else 0 with hg
  obtain ⟨b₀, hb₀, hmax⟩ := B.exists_max_image g hB
  refine ⟨b₀, hb₀, ?_⟩
  have key : ∀ F : Ω₁ → Ω₂ → h_step_14797 → Prop, (aux_sym_4778.aux_sym_250 (A ×ˢ B ×ˢ C)).aux_sym_10912 (fun ω => F ω.1 ω.2.1 ω.2.2) =
      (∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, if F a b c then (1 : ℝ) else 0) * (1 / #(A ×ˢ B ×ˢ C)) := by
    intro F
    simp only [aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_sym_250, sum_filter, sum_product]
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

end AuxNs3019.AuxNs6261.FinsetSumNs10
