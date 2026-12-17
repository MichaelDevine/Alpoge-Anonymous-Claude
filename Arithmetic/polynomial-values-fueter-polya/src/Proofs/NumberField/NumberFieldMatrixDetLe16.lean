module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem matrix_le_of_det_trace_lem (hT : AuxStruct167) (p : ℕ) [Fact p.Prime] (l : ℕ) (hl : l.Prime)
    (h_step_27671 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (τ₁ τ₂ : ℍ) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hτ₁ : aux_sym_9908 A₁ τ₁ τ₁) (hτ₂ : aux_sym_9908 A₂ τ₂ τ₂)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det ≠ 0)
    (h_step_19888 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ ∨
      (τ₁ = τ₂ ∧ A₁ = A₂ ∧ ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧
        J.trace = 0 ∧ J ≠ 0 ∧ A₁.map ((↑) : ℤ → ZMod p) * J = c • (J * A₁.map ((↑) : ℤ → ZMod p)))) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ τ₁ τ₂ ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → AuxNs1222 ψ ((k : ℤ) • X₀) := by
  have hns : ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → ∀ s : ℤ, A ≠ s • 1 := by
    intro A hA s hs
    rw [hs, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hA
    have h2 : (s.natAbs ^ 2 : ℕ) = l := by
      have := congrArg Int.natAbs hA
      rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)
  rcases h_step_19888 with h | ⟨rfl, rfl, a, c, J, rfl, h_step_55578, -, aux_sym_5952⟩
  · exact hT.fld_1843 p l h_step_27671 A₁ A₂ hA₁ hA₂ (hns A₁ hA₁) (hns A₂ hA₂) τ₁ τ₂ hτ₁ hτ₂ _ hψ h
  · by_cases hc : c = 1
    · subst hc
      rw [one_smul] at aux_sym_5952
      refine hT.fld_1843 p l h_step_27671 A₁ A₁ hA₁ hA₁ (hns A₁ hA₁) (hns A₁ hA₁) τ₁ τ₁ hτ₁ hτ₁ _ hψ ?_
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, aux_sym_5952]
    · exact ⟨_, hT.fld_1067 p l h_step_27671 A₁ hA₁ (hns A₁ hA₁) τ₁ hτ₁ J c h_step_55578 hc aux_sym_5952 a⟩

end AuxNs3019
