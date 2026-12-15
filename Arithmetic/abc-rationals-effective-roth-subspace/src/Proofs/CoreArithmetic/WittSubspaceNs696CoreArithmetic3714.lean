import Proofs.WittSubspace.Subspace2MvpolyPolyFinrankPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2

theorem core_arithmetic_prop_lem_3714 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : MvpolyPolyDiscrStruct4 d ι κ n s k J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : MvpolyPolyDiscrStruct4 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 matrix_eq_zero_lem_168).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem core_arithmetic_le_lem_3774 : IsWittSubspaceEqPred1494 := by
  intro B blockSize hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  have hsq : k * k ≤ blockSize k := by rw [← pow_two]; exact hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans h_le_hyp_916) (core_arithmetic_eq_lem_23628.trans h_le_hyp_916)
  refine core_arithmetic_prop_lem_3714 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 hC) ?_ ?_
  · unfold kappa31
    nlinarith [Nat.zero_le (B (blockSize k)), Nat.zero_le (blockSize k)]
  · unfold kappa31
    nlinarith [Nat.zero_le (B (blockSize k)), Nat.zero_le (blockSize k)]

end ExplicitBounds.WittSubspaceNs696
