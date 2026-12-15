module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def IsMatrixDetPrimeExistsPred6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ, A₁.det = l → A₂.det = l → (∀ s : ℤ, A₁ ≠ s • 1) →
    (∀ s : ℤ, A₂ ≠ s • 1) → ∀ τ₁ τ₂ : ℍ, CoreArithmeticNs3616 A₁ τ₁ τ₁ → CoreArithmeticNs3616 A₂ τ₂ τ₂ →
    ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 →
    ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ →
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, CoreArithmeticNs3616 X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → CombinatoricsGraphNs160 ψ ((k : ℤ) • X₀)

def IsMatrixDetPrimeEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = l → (∀ s : ℤ, A ≠ s • 1) → ∀ τ : ℍ, CoreArithmeticNs3616 A τ τ →
    ∀ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), J.trace = 0 → c ≠ 1 →
    A.map ((↑) : ℤ → ZMod p) * J = c • (J * A.map ((↑) : ℤ → ZMod p)) → ∀ a : ZMod p,
    CoreArithmeticNs3616 (2 • A - A.trace • 1) τ τ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) →
        CombinatoricsGraphNs160 (a • 1 + J) ((k : ℤ) • (2 • A - A.trace • 1))

end Corollaries
