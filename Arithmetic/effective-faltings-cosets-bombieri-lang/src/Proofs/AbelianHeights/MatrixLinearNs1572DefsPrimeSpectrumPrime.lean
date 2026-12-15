module
public import Proofs.TensorLiouville.MatrixLinearNs1572PrimeSpectrumIdeal
public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

noncomputable section

namespace Corollaries.MatrixLinearNs1572

open NumberField IsDedekindDomain Module Polynomial AbcStatement

section Defs

variable {F : Type} [Field F] [NumberField F]

def primeSpectrumValPrimeSpectrumDef (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def IsMatrixLinearExistsPred462 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def IsPrimeSpectrumIdealNormIdealLtPred (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (IsMatrixLinearExistsPred462 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def valDef_12 (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (primeSpectrumValPrimeSpectrumDef v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def IsValPrimeSpectrumNePred {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def absDef_524 (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def AbelianHeightsStruct102 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    IsPrimeSpectrumIdealNormIdealLtPred y ≤ ht y ∧ (y ≠ 0 → valDef_12 y ≤ ht y)

def PrimeSpectrumValSumStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → IsValPrimeSpectrumNePred v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, primeSpectrumValPrimeSpectrumDef v (z - p i) + IsMatrixLinearExistsPred462 v z + ∑ i, primeSpectrumValPrimeSpectrumDef v (w - q i) + IsMatrixLinearExistsPred462 v w

open scoped Classical in
def InjSumStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        IsPrimeSpectrumIdealNormIdealExistsPred40 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def IsAbelianHeightsEqPred1126 : Prop := AbelianHeightsStruct102 → PrimeSpectrumValSumStruct → InjSumStruct4

def MvpolyPolyInjStruct12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ArtinGaloisNs2906 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def IsAbelianHeightsEqPred126 : Prop :=
  InjSumStruct4 → Corollaries.ArtinGaloisStruct172 → Corollaries.LogStruct28 → MvpolyPolyInjStruct12

def MvpolyPolyInjStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ArtinGaloisNs2906 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def IsAbelianHeightsEqPred56 : Prop := MvpolyPolyInjStruct12 → MvpolyPolyInjStruct6

def FinrankStruct20 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def MvpolyPolyFinrankStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def IsAbelianHeightsEqPred54 : Prop :=
  FinrankStruct20 → MvpolyPolyFinrankStruct18 → MvpolyPolyInjStruct6 → IsTensorLiouvilleEqPred56

def IsAbelianHeightsEqPred1174 : Prop := IsMvpolyPolyInjExistsPred10 → IsMvpolyPolyInjExistsPred

def IsAbelianHeightsEqPred202 : Prop := IsMvpolyPolyInjExistsPred → IsMvpolyPolyEuclidExistsPred2

def IsSeparableNatDegAbsLePred : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def IsAbelianHeightsEqPred1036 : Prop := IsCoprimeSeparableNatDegExistsPred → IsSeparableNatDegAbsLePred

def IsNcardAbsNeZeroPred2 : Prop :=
  ∀ S : Set ℂ, Corollaries.IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def IsAbelianHeightsEqPred52 : Prop := IsSeparableNatDegAbsLePred → IsNcardAbsNeZeroPred2

def IsNcardNeZeroPred2 : Prop :=
  ∀ S : Set ℂ, Corollaries.IsNormExistsPred32 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ absDef_524 a b c).Infinite → (S \ absDef_524 a b c).encard ≤ 4

def IsAbelianHeightsEqPred712 : Prop := IsNcardAbsNeZeroPred2 → IsNcardNeZeroPred2

def IsNcardLePred : Prop :=
  ∀ S : Set ℂ, Corollaries.IsNormExistsPred32 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def IsAbelianHeightsEqPred862 : Prop := IsNcardNeZeroPred2 → IsNcardLePred

def IsAbelianHeightsEqPred1058 : Prop :=
  IsNcardNeZeroPred2 → IsNcardLePred → IsEuclidNcardNeZeroPred ∧ IsEuclidNcardLePred

end Corollaries.MatrixLinearNs1572
