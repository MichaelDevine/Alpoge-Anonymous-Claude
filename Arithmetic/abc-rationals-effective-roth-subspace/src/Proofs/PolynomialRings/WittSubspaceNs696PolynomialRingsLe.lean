import Proofs.WittSubspace.Subspace2MvpolyPolyFinrankPart2
import Proofs.MatrixLinear.WittSubspaceNs940MatrixLinearPred58
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial _root_.NumberField Arithmetic2

theorem polynomial_rings_le_lem_1314 : IsWittSubspaceLtPred56 := by
  intro d ι κ _ _ n s k J₀ Q hk h F _ _ hd J z ρ u g τ γ M matrix_eq_zero_lem_168 hD hz hρ hu hM h_matrix_hyp_10
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by positivity
  have hc : (0 : ℝ) < 5 * k := by positivity
  have ConvexMeasureNs1902 : 0 ≤ J := (Nat.cast_nonneg J₀).trans matrix_eq_zero_lem_168
  have h_le_hyp_916 : k ≤ 5 * k ^ 2 := by nlinarith
  have h_le_hyp_4674 : J ≤ 5 * k * J := by nlinarith
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hσ, hG⟩ := h F hd (5 * k * J) z ρ u g (fun l => τ l / (5 * k))
    (fun j => γ j / (5 * k)) M (matrix_eq_zero_lem_168.trans h_le_hyp_4674) (hD.trans h_le_hyp_4674)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨(hρ i).1.trans h_le_hyp_916, fun a => ((hρ i).2.1 a).trans h_le_hyp_4674, (hρ i).2.2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨h₁.trans h_le_hyp_916, by linarith, div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (5 * k) + 1 / ((5 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (5 * k) := by
        push_cast
        field_simp
      have e₂ : (g j : ℝ) * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / (5 * k * J)) =
          (g j : ℝ) * (Arithmetic2.artinGaloisDef (Algebra.norm ℤ (z (u j))) / J) / (5 * k) := by
        rw [mul_comm (5 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (h_matrix_hyp_10.trans (mul_le_mul (Nat.cast_le.2 h_le_hyp_916) h_le_hyp_4674 ConvexMeasureNs1902 (Nat.cast_nonneg _)))
  exact ⟨p, hp, σ, h_not_hyp_164, h_le_hyp_916.trans_lt hkp, hσ, fun G hG' =>
    hG G (WittSubspaceNs940.matrix_linear_le_of_prime_lem_32 p _ n h_le_hyp_916 hc _ (fun q : ι × Fin d => τ q.1) γ _ s hG')⟩

end ExplicitBounds.WittSubspaceNs696
