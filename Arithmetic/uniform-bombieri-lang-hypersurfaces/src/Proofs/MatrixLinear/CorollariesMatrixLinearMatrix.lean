module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem matrix_linear_prop_of_matrix_det_lem_32 (hT : AbelianHeightsStruct128) (p : ℕ) [Fact p.Prime] (l : ℕ) (hl : l.Prime)
    (h_log_le_hyp_540 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (τ₁ τ₂ : ℍ) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hτ₁ : CoreArithmeticNs3616 A₁ τ₁ τ₁) (hτ₂ : CoreArithmeticNs3616 A₂ τ₂ τ₂)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det ≠ 0)
    (h_step_hyp_22504 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ ∨
      (τ₁ = τ₂ ∧ A₁ = A₂ ∧ ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧
        J.trace = 0 ∧ J ≠ 0 ∧ A₁.map ((↑) : ℤ → ZMod p) * J = c • (J * A₁.map ((↑) : ℤ → ZMod p)))) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X₀ τ₁ τ₂ ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀) := by
  have hns : ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → ∀ s : ℤ, A ≠ s • 1 := by
    intro A hA s hs
    rw [hs, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hA
    have h2 : (s.natAbs ^ 2 : ℕ) = l := by
      have := congrArg Int.natAbs hA
      rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)
  rcases h_step_hyp_22504 with h | ⟨rfl, rfl, a, c, J, rfl, h_step_hyp_62786, -, matrix_eq_zero_lem_168⟩
  · exact hT.val_fld_4176 p l h_log_le_hyp_540 A₁ A₂ hA₁ hA₂ (hns A₁ hA₁) (hns A₂ hA₂) τ₁ τ₂ hτ₁ hτ₂ _ hψ h
  · by_cases hc : c = 1
    · subst hc
      rw [one_smul] at matrix_eq_zero_lem_168
      refine hT.val_fld_4176 p l h_log_le_hyp_540 A₁ A₁ hA₁ hA₁ (hns A₁ hA₁) (hns A₁ hA₁) τ₁ τ₁ hτ₁ hτ₁ _ hψ ?_
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, matrix_eq_zero_lem_168]
    · exact ⟨_, hT.val_fld_2392 p l h_log_le_hyp_540 A₁ hA₁ (hns A₁ hA₁) τ₁ hτ₁ J c h_step_hyp_62786 hc matrix_eq_zero_lem_168 a⟩

end Corollaries
