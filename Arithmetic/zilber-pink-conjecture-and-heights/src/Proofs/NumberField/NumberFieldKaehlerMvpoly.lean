module
public import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly49

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section AuxNs6103

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def aux_sym_9361 (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (b : aux_sym_10374 g M) : Subalgebra L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => auxDef_13540 hM ρ c / auxDef_13540 hM ρ b)

def numberFieldMvpolyAlgHomDef_5 [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (b : aux_sym_10374 g M) :
    Subring (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
  Subring.closure ({k | ((algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => auxDef_13540 hM ρ c / auxDef_13540 hM ρ b)

def kaehlerMvpolyAlgHomDef (hM : 0 < M) (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F)
    (b : aux_sym_10374 g M) (I : Fin g → aux_sym_10374 g M) :
    ⋀[intermediateFieldMvpolyAlgHomDef_5 hM ρ]^g Ω[intermediateFieldMvpolyAlgHomDef_5 hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (auxDef_13540 hM ρ (I j) / auxDef_13540 hM ρ b)

end AuxNs6103

def kaehlerSubringSumDef {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace AuxNs1953

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g)

def numberFieldAlgHomDef_22 : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLatticeInternal O (algebraMap L K' c) (m.kaehlerAlgHomCoeffDef L' K')

def algHomSubringDef : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, kaehlerSubringSumDef (S k) (algebraMap L K c) (m.kaehlerAlgHomCoeffDef L K)

end AuxNs1953

def numberFieldAlgHomDef_13 : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlaceInternal w w' →
    ∀ c : L, normalizedLogAbs_2 w w' (algebraMap L L' c) = normalizedLogAbs_2 w w c

def matrixComplexDef_61 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ c : aux_sym_10374 g M, ∃ z : Fin g → ℂ, aux_sym_3667 M τ z c ≠ 0

def mvpolyMatrixRingHomDef_28 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ →
        ∀ c, auxDef_13540 hM ρ c ≠ 0

def auxDef_1127 : Prop := matrixComplexDef_61 → mvpolyMatrixRingHomDef_28

def mvpolyMatrixRingHomDef_25 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), AuxNs1421 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F), mvpolyMatrixRingHomDef_8 L i τ M F ρ →
        ∀ O : ValuationSubring (intermediateFieldMvpolyAlgHomDef_5 hM ρ), ∃ b, ∀ c,
          auxDef_13540 hM ρ c / auxDef_13540 hM ρ b ∈ O

def auxDef_9290 : Prop := mvpolyMatrixRingHomDef_28 → mvpolyMatrixRingHomDef_25

def numberFieldMvpolyMatrixDef_55 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∀ b, ∃ (n : ℕ) (a : Fin n → intermediateFieldMvpolyAlgHomDef_5 hM ρ)
            (I : Fin n → Fin g → aux_sym_10374 g M), (∀ j, a j ∈ aux_sym_9361 hM ρ b) ∧
              m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) = ∑ j, a j • kaehlerMvpolyAlgHomDef hM ρ b (I j)

def numberFieldMvpolyMatrixDef_12 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ c : L, c ≠ 0 ∧ ∀ b, kaehlerSubringSumDef (numberFieldMvpolyAlgHomDef_5 hM ρ b)
            (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) c) (m.kaehlerAlgHomCoeffDef L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))

def auxDef_14165 : Prop := mvpolyMatrixRingHomDef_28 → numberFieldMvpolyMatrixDef_55 → numberFieldMvpolyMatrixDef_12

def numberFieldMvpolyMatrixDef_24 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          m.algHomSubringDef

def auxDef_12708 : Prop := mvpolyMatrixRingHomDef_25 → numberFieldMvpolyMatrixDef_12 → numberFieldMvpolyMatrixDef_24

def numberFieldDef_234 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g),
    m.algHomSubringDef → m.numberFieldAlgHomDef_22

def numberFieldDef_33 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g),
    m.numberFieldAlgHomDef_22 → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.intermediateFieldNumberFieldIdealDef w ≤ (normalizedLogAbs_2 w w c : EReal)

def numberFieldMvpolyMatrixDef_14 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.intermediateFieldNumberFieldIdealDef w

def auxDef_4365 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AuxNs1953 L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.intermediateFieldNumberFieldIdealDef w ≤ (normalizedLogAbs_2 w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.intermediateFieldNumberFieldIdealDef w) → (Function.support m.intermediateFieldNumberFieldIdealDef).Finite

def numberFieldMvpolyMatrixDef_36 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.intermediateFieldNumberFieldIdealDef w ≤ (normalizedLogAbs_2 w w c : EReal)

def numberFieldMvpolyMatrixDef_53 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      mvpolyMatrixIdealDef_3 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F),
        mvpolyMatrixRingHomDef_8 L i τ M F ρ → ∀ m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g, m.AuxNs315 →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.intermediateFieldNumberFieldIdealDef w ≤ (normalizedLogAbs_2 w w c : EReal)) ∧
          (Function.support m.intermediateFieldNumberFieldIdealDef).Finite

end aux_sym_5167.aux_sym_6953
