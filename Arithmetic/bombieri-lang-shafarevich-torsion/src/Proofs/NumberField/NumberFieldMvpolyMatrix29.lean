import Proofs.General.AuxModule44
import Proofs.NumberField.NumberFieldMvpolyMatrix7
import Proofs.Matrix.MatrixDetComplexEq12

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

def matrixComplexDef_8 (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
    ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (mvpolyMatrixIdealDef_10 L i τ M) = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M)
        (ε : aux_sym_10374 g M → ℂ) (κ : ℂ), AuxNs1421 τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          mvpolyMatrixIdealDef_10 L i τ M = mvpolyMatrixIdealDef_7 L s τ' M σ ε ∧
          (fun c => ε c * matrixComplexDef_138 M τ' (σ c)) = κ • (s ∘ y)

def aux_sym_408 (g : ℕ) : ℕ := aux_sym_5756 g * auxDef_8533 g

def auxDef_2219 : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, aux_sym_408 g ∣ M → matrixComplexDef_8 g M ∧ numberFieldMvpolyMatrixDef_8 g M hM

variable {g : ℕ}

noncomputable def matrixComplexDef_56 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (aux_sym_822 (aux_decl_185 M l).1 ⬝ᵥ aux_sym_822 (aux_decl_185 M l).2) * matrixComplexSumDef_10 true Ω z (aux_decl_185 M l) (.inl (.inl true))

noncomputable def matrixComplexDef_127 (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : aux_sym_10374 g M) : ℂ :=
  matrixComplexDef_56 M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end AuxNs4304
