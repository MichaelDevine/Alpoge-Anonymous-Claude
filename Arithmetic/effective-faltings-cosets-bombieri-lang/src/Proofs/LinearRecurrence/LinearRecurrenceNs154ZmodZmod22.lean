module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154PrimeNeZero

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

def zmodZmodDef_22 (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def IsNatDegEqPred2 : Prop := ∀ g : ℤ[X], (zmodZmodDef_22 g).IsHomogeneous (g.natDegree + 1)

def PolynomialRingsNs2244 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (zmodZmodDef_22 g))

def PolynomialRingsNs562 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((zmodZmodDef_22 g).coeff c) ≤ B

def IsLinearRecurrenceEqPred188 : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    Arithmetic2.WittSubspaceNs82.coeffSumDef_4 (zmodZmodDef_22 g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * Corollaries.coeffNatDegSumDef_18 g a b : ℤ) : 𝓞 ℚ)

def AbelianHeightsNs184 : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    Arithmetic2.WittSubspaceNs82.coeffSumDef_4 G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      Arithmetic2.WittSubspaceNs82.IsPrimeSpectrumIdealNormIdealLtPred10 q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (AbcStatement.naturalRadical c.natAbs)

def AbelianHeightsNs62 : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    AbcStatement.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def IsLinearRecurrenceNeZeroPred : Prop := Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end Arithmetic2.LinearRecurrenceNs154
