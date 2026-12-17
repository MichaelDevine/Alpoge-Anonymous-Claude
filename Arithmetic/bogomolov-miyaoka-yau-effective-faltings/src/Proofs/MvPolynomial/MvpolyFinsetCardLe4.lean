import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open MvPolynomial Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1303
open Fintype (card)

namespace AuxNs1887

private lemma card_sum_le_lem_15 (γ : Type) [Fintype γ] (y : γ → ℚ) (J : ℝ)
    (hy : ∀ k, logHeight₁ (y k) ≤ 2 * J) (aux_sym_5952 : 1 ≤ J) :
    1 + ∑ k, logHeight₁ (y k) ≤ (1 + 2 * card γ) * J := by
  have hs : ∑ k, logHeight₁ (y k) ≤ ∑ _k : γ, 2 * J := Finset.sum_le_sum fun k _ => hy k
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith

end AuxNs1887

open AuxNs1887 in
theorem aux_decl_469 : AuxNs1887 := by
  intro hP γ _ N g A τ y J hτ hy aux_sym_5952 hN hA
  have h_step_35628 : (0 : ℝ) ≤ J := le_trans zero_le_one aux_sym_5952
  have h_step_12338 : ∀ l, logHeight₁ (aeval y (τ l)) ≤ (g * (1 + 2 * card γ) : ℝ) * J := fun l => by
    have h1 := hP γ g (τ l) y (hτ l)
    have h2 := card_sum_le_lem_15 γ y J hy aux_sym_5952
    calc logHeight₁ (aeval y (τ l)) ≤ g * (1 + ∑ k, logHeight₁ (y k)) := h1
      _ ≤ g * ((1 + 2 * card γ) * J) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg g)
      _ = (g * (1 + 2 * card γ) : ℝ) * J := by ring
  have hsum : ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
    calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ ∑ _l : Fin N, (g * (1 + 2 * card γ) : ℝ) * J :=
          Finset.sum_le_sum fun l _ => h_step_12338 l
      _ = N * ((g * (1 + 2 * card γ) : ℝ) * J) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_35558 : (N * (g * (1 + 2 * card γ)) : ℝ) ≤ A := by
    have : N * (g * (1 + 2 * card γ)) ≤ A :=
      le_trans (Nat.mul_le_mul_right _ hN) (by rw [← mul_assoc]; exact hA)
    exact_mod_cast this
  calc ∑ l, logHeight₁ (aeval y (τ l)) ≤ N * ((g * (1 + 2 * card γ) : ℝ) * J) := hsum
    _ = (N * (g * (1 + 2 * card γ)) : ℝ) * J := by ring
    _ ≤ A * J := mul_le_mul_of_nonneg_right h_step_35558 h_step_35628

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
