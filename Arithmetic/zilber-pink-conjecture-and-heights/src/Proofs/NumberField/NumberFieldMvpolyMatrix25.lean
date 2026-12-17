module
public import Proofs.NumberField.NumberFieldMvpolyMatrix32
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField

def matrixRingHomComplexDef_5 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      matrixDef_304 M γ → AuxNs1421 τ →
        mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) (matrixComplexDef_3 γ τ) M = mvpolyMatrixIdealDef_10 ℂ (RingHom.id ℂ) τ M

def numberFieldRingHomComplexDef_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def numberFieldMvpolyIdealDef_14 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def auxDef_2085 : Prop :=
  numberFieldRingHomComplexDef_4 → numberFieldMvpolyIdealDef_14

def matrixComplexDef_71 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexDef_138 M τ ≠ 0

def auxDef_6929 : Prop :=
  matrixComplexDef_154 → matrixComplexDef_71

def auxDef_8572 : Prop :=
  matrixComplexDef_71 →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → mvpolyMatrixRingHomDef g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → matrixComplexDef_196 g M) →
    matrixRingHomComplexDef_5 → numberFieldMvpolyIdealDef_14 → auxDef_9123

end aux_sym_5167.aux_sym_6953
