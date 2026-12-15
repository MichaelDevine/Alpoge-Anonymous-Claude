module
public import Proofs.AbelianHeights.AbelianHeightsNs168
public import Proofs.ArtinGalois.AbelianHeightsMatrixLinearLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section WittSubspaceNs1084

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def mvpolyPolyDef_1234 (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (b : CoreArithmeticNs3768 g M) : Subalgebra L (mvpolyPolyDef_804 hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b)

def mvpolyPolyDef_552 [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F) (b : CoreArithmeticNs3768 g M) :
    Subring (mvpolyPolyDef_804 hM ρ) :=
  Subring.closure ({k | ((algebraMap L (mvpolyPolyDef_804 hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b)

def mvpolyPolyDef_510 (hM : 0 < M) (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F)
    (b : CoreArithmeticNs3768 g M) (I : Fin g → CoreArithmeticNs3768 g M) :
    ⋀[mvpolyPolyDef_804 hM ρ]^g Ω[mvpolyPolyDef_804 hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (IsDiffMatrixMatrixEventuallyPred hM ρ (I j) / IsDiffMatrixMatrixEventuallyPred hM ρ b)

end WittSubspaceNs1084

def IsAbelianHeightsPropPred4 {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace AbelianHeightsNs168

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g)

def IsPrimeSpectrumValExistsPred10 : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLattice O (algebraMap L K' c) (m.primeSpectrumCoeffDef L' K')

def IsAbelianHeightsExistsPred34 : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, IsAbelianHeightsPropPred4 (S k) (algebraMap L K c) (m.primeSpectrumCoeffDef L K)

end AbelianHeightsNs168

def IsPrimeSpectrumEqPred4 : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlace w w' →
    ∀ c : L, normalizedLogAbs w w' (algebraMap L L' c) = normalizedLogAbs w w c

def IsMatrixExistsPred62 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : CoreArithmeticNs3768 g M, ∃ z : Fin g → ℂ, matrixDef_362 M τ z c ≠ 0

def IsMvpolyPolyMatrixNeZeroPred16 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ →
        ∀ c, IsDiffMatrixMatrixEventuallyPred hM ρ c ≠ 0

def IsAbelianHeightsEqPred82 : Prop := IsMatrixExistsPred62 → IsMvpolyPolyMatrixNeZeroPred16

def IsMvpolyPolyMatrixExistsPred124 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F), IsMvpolyPolyPropPred40 L i τ M F ρ →
        ∀ O : ValuationSubring (mvpolyPolyDef_804 hM ρ), ∃ b, ∀ c,
          IsDiffMatrixMatrixEventuallyPred hM ρ c / IsDiffMatrixMatrixEventuallyPred hM ρ b ∈ O

def IsAbelianHeightsEqPred776 : Prop := IsMvpolyPolyMatrixNeZeroPred16 → IsMvpolyPolyMatrixExistsPred124

def IsMvpolyPolyMatrixExistsPred152 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∀ b, ∃ (n : ℕ) (a : Fin n → mvpolyPolyDef_804 hM ρ)
            (I : Fin n → Fin g → CoreArithmeticNs3768 g M), (∀ j, a j ∈ mvpolyPolyDef_1234 hM ρ b) ∧
              m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ) = ∑ j, a j • mvpolyPolyDef_510 hM ρ b (I j)

def IsMvpolyPolyMatrixExistsPred24 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ c : L, c ≠ 0 ∧ ∀ b, IsAbelianHeightsPropPred4 (mvpolyPolyDef_552 hM ρ b)
            (algebraMap L (mvpolyPolyDef_804 hM ρ) c) (m.primeSpectrumCoeffDef L (mvpolyPolyDef_804 hM ρ))

def IsAbelianHeightsEqPred1188 : Prop := IsMvpolyPolyMatrixNeZeroPred16 → IsMvpolyPolyMatrixExistsPred152 → IsMvpolyPolyMatrixExistsPred24

def IsMvpolyPolyMatrixExistsPred62 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          m.IsAbelianHeightsExistsPred34

def IsAbelianHeightsEqPred1046 : Prop := IsMvpolyPolyMatrixExistsPred124 → IsMvpolyPolyMatrixExistsPred24 → IsMvpolyPolyMatrixExistsPred62

def AbelianHeightsStruct234 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g),
    m.IsAbelianHeightsExistsPred34 → m.IsPrimeSpectrumValExistsPred10

def PrimeSpectrumStruct6 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g),
    m.IsPrimeSpectrumValExistsPred10 → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ (normalizedLogAbs w w c : EReal)

def IsMvpolyPolyMatrixExistsPred30 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w

def SuppStruct4 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AbelianHeightsNs168 L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ (normalizedLogAbs w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w) → (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite

def IsMvpolyPolyMatrixExistsPred100 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ (normalizedLogAbs w w c : EReal)

def IsMvpolyPolyMatrixExistsPred140 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      IsMatrixPropPred16 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F),
        IsMvpolyPolyPropPred40 L i τ M F ρ → ∀ m : AbelianHeightsNs168 L (mvpolyPolyDef_804 hM ρ) g, m.Regular2 →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w ≤ (normalizedLogAbs w w c : EReal)) ∧
          (Function.support m.PrimeSpectrumInjPrimeSpectrumStruct).Finite

end Arithmetic2.AbelianHeights
