module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def matrixDetZmodDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ, A₁.det = l → A₂.det = l → (∀ s : ℤ, A₁ ≠ s • 1) →
    (∀ s : ℤ, A₂ ≠ s • 1) → ∀ τ₁ τ₂ : ℍ, aux_sym_9908 A₁ τ₁ τ₁ → aux_sym_9908 A₂ τ₂ τ₂ →
    ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 →
    ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ →
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, aux_sym_9908 X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → AuxNs1222 ψ ((k : ℤ) • X₀)

def matrixDetTraceDef_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = l → (∀ s : ℤ, A ≠ s • 1) → ∀ τ : ℍ, aux_sym_9908 A τ τ →
    ∀ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), J.trace = 0 → c ≠ 1 →
    A.map ((↑) : ℤ → ZMod p) * J = c • (J * A.map ((↑) : ℤ → ZMod p)) → ∀ a : ZMod p,
    aux_sym_9908 (2 • A - A.trace • 1) τ τ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) →
        AuxNs1222 (a • 1 + J) ((k : ℤ) • (2 • A - A.trace • 1))

end AuxNs3019
