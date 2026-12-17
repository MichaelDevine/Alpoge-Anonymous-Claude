module
public import Proofs.General.AuxLemmas308
public import Proofs.Galois.GaloisIntermediateFieldNumberField4
public import Proofs.Measure.MeasureNumberFieldMvpoly3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

def numberFieldPlaceMvpolyDef_19 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ numberFieldMvpolyMatrixDef_28 g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → numberFieldMvpolyMatrixDef_16 hM ρ y N₁ →
        ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.intermediateFieldNumberFieldIdealDef w

def auxDef_12294 : Prop :=
  numberFieldPlaceMvpolyDef_19 → numberFieldMvpolyMatrixDef_34 → numberFieldRingHomAlgHomDef → numberFieldPlaceRingHomDef_4 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_4 g M hM) →
    numberFieldMvpolyMatrixDef_35

def auxDef_3969 : Prop :=
  numberFieldPlaceMvpolyDef_19 → numberFieldMvpolyMatrixDef_34 → numberFieldRingHomAlgHomDef → numberFieldPlaceRingHomDef_4 →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → numberFieldMvpolyMatrixDef_4 g M hM) →
    numberFieldMvpolyMatrixDef_14

end aux_sym_5167.aux_sym_6953
