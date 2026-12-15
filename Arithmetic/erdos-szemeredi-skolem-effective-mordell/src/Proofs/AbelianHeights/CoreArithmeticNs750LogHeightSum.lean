import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial Height Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Fintype (card)

namespace AbelianHeightsNs154

private lemma log_height_sum_le_lem_12 (γ : Type) [Fintype γ] (y : γ → ℚ) (J : ℝ)
    (hy : ∀ k, logHeight₁ (y k) ≤ 2 * J) (matrix_eq_zero_lem_168 : 1 ≤ J) :
    1 + ∑ k, logHeight₁ (y k) ≤ (1 + 2 * card γ) * J := by
  have hs : ∑ k, logHeight₁ (y k) ≤ ∑ _k : γ, 2 * J := Finset.sum_le_sum fun k _ => hy k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith

end AbelianHeightsNs154

open AbelianHeightsNs154 in
theorem abelian_heights_le_lem_32 : AbelianHeightsNs154 := by
  intro hP γ _ N g A τ y J hτ hy matrix_eq_zero_lem_168 hN hA
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := le_trans zero_le_one matrix_eq_zero_lem_168
  have h_abs_hyp_36 : ∀ l, logHeight₁ (aeval y (τ l)) ≤ (g * (1 + 2 * card γ) : ℝ) * J := fun l => by
    have h1 := hP γ g (τ l) y (hτ l)
    have h2 := log_height_sum_le_lem_12 γ y J hy matrix_eq_zero_lem_168
    calc logHeight₁ (aeval y (τ l)) ≤ g * (1 + ∑ k, logHeight₁ (y k)) := h1
      _ ≤ g * ((1 + 2 * card γ) * J) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)
      _ = (g * (1 + 2 * card γ) : ℝ) * J := by ring
  have hsum : ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
    calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ ∑ _l : Fin N, (g * (1 + 2 * card γ) : ℝ) * J :=
          Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
      _ = N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_mem_hyp_2742 : (N * (g * (1 + 2 * card γ)) : ℝ) ≤ A := by
    have : N * (g * (1 + 2 * card γ)) ≤ A :=
      le_trans (Nat.mul_le_mul_right _ hN) (by rw [← mul_assoc]; exact hA)
    exact_mod_cast this
  calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := hsum
    _ = (N * (g * (1 + 2 * card γ)) : ℝ) * J := by ring
    _ ≤ A * J := mul_le_mul_of_nonneg_right h_mem_hyp_2742 h_lt_hyp_1466

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
