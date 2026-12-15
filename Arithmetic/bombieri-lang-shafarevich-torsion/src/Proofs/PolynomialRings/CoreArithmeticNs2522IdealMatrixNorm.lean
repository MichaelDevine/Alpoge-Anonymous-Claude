import Proofs.CoreArithmetic.CoreArithmeticUnitPart32
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixMatrix12
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixAbs4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

def IsIdealMatrixNormExistsPred (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
    IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (mvpolyPolyIdealDef_176 L i τ M) = mvpolyPolyIdealDef_176 ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
        (ε : CoreArithmeticNs3768 g M → ℂ) (κ : ℂ), Siegel τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          mvpolyPolyIdealDef_176 L i τ M = mvpolyPolyIdealDef_146 L s τ' M σ ε ∧
          (fun c => ε c * matrixDef_668 M τ' (σ c)) = κ • (s ∘ y)

def polynomialRingsDef_48 (g : ℕ) : ℕ := coreArithmeticDef_1530 g * polynomialRingsDef_776 g

def IsMatrixLtPred8 : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, polynomialRingsDef_48 g ∣ M → IsIdealMatrixNormExistsPred g M ∧ IsMvpolyPolyMatrixExistsPred18 g M hM

variable {g : ℕ}

noncomputable def matrixDef_318 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (artinGaloisDef_132 (core_arithmetic_eq_lem_118 M l).1 ⬝ᵥ artinGaloisDef_132 (core_arithmetic_eq_lem_118 M l).2) * matrixDef_430 true Ω z (core_arithmetic_eq_lem_118 M l) (.inl (.inl true))

noncomputable def matrixDef_600 (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CoreArithmeticNs3768 g M) : ℂ :=
  matrixDef_318 M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end CoreArithmeticNs2522
