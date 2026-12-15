module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def IsMvpolyPolyPrimeSpectrumLtPred2 (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def mvpolyPolyCoeffDef_26 (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def FinrankSeparableCoeffStruct (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * AbcStatement.ht x ≤ IsMvpolyPolyPrimeSpectrumLtPred2 g x + ((n : ℝ) - 1 - δ) * A * (Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F + B)

def NatDegStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (mvpolyPolyCoeffDef_26 g).IsHomogeneous (g.natDegree + 1)

def PolynomialRingsNs1972 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyCoeffDef_26 g))

def PolynomialRingsNs1268 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 (g.coeff i) ≤ B) →
    ∀ c, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((mvpolyPolyCoeffDef_26 g).coeff c) ≤ B

def NatDegStruct36 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (mvpolyPolyCoeffDef_26 g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def AbelianHeightsNs114 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    Arithmetic2.WittSubspaceNs82.IsPrimeSpectrumIdealNormIdealLtPred10 (g.natDegree + 1) (mvpolyPolyCoeffDef_26 g) a b ≤ IsMvpolyPolyPrimeSpectrumLtPred2 g ((a : F) / b)

def AbelianHeightsNs218 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ IsMvpolyPolyPrimeSpectrumLtPred2 g x) ∧ 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def CoreArithmeticNs3180 : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → IsLogCoprimeSeparableNeZeroPred n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries.coeffNatDegSumDef_18 g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 g a b).natAbs : ℝ)

end Arithmetic2.LinearRecurrenceNs154
