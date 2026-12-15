module
public import Proofs.CoreArithmetic.ArtinGaloisNs2296CoreArithmetic728

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real Corollaries

def IsSeparableCoeffNatDegLePred18 (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(absDef_158 f k N L : ℝ) - primeProdDef_2 f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def IsLinearRecurrenceEqPred74 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K →
    IsSeparableCoeffNatDegLePred18 (coreArithmeticDef_1662 K)

def IsPrimeSeparableCoeffExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      coreArithmeticDef_278 f.natDegree H k ≤ primeProdDef_2 f k

def IsPrimeSeparableCoeffExistsPred (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ IsMvpolyPolyPrimeNeZeroPred k (f.eval m)

def IsLinearRecurrenceEqPred30 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K →
    IsPrimeSeparableCoeffExistsPred (coreArithmeticDef_524 K)

open scoped Classical in
def IsAbsLePred60 (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def IsLinearRecurrenceEqPred12 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K →
    IsAbsLePred60 (coreArithmeticDef_2700 K)

def IsLinearRecurrenceExistsPred42 (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def IsLinearRecurrenceEqPred176 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K →
    IsLinearRecurrenceExistsPred42 (fun a => coreArithmeticDef_2700 K a 1)

def IsComputableEqPred94 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        coreArithmeticDef_1662 K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => coreArithmeticDef_524 K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => coreArithmeticDef_2700 K x.1 x.2)

def IsPolyDerivSeparableExistsPred2 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (coreArithmeticDef_728 f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def IsCoeffNatDegAbsNeZeroPred : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (prodDef_42 f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((prodDef_42 f J l).coeff i : ℝ)| ≤
        coreArithmeticDef_274 f.natDegree H J l

def IsSeparableCoeffAbsLePred : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((prodDef_42 f J (coreArithmeticDef_1138 H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def IsPrimeSeparableCoeffExistsPred4 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * coreArithmeticDef_1138 H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * coreArithmeticDef_1138 H : ℕ))} ≤
          coreArithmeticDef_1550 K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def IsLinearRecurrenceEqPred120 : Prop :=
  IsCoeffNatDegAbsNeZeroPred → IsSeparableCoeffAbsLePred → IsPrimeSeparableCoeffExistsPred4

def IsAbsSumLePred30 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, coreArithmeticDef_728 f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - primeProdDef_2 f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - primeProdDef_2 f k ≤
          (f.natDegree : ℝ) / z

def IsLinearRecurrenceEqPred106 : Prop := IsPolyDerivSeparableExistsPred2 → IsPolyDerivPrimeLePred → IsAbsSumLePred30

open scoped Classical in
def IsPrimeAbsProdLePred : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (absDef_74 f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def IsPrimeSeparableCoeffExistsPred6 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IsSeparableCoeffNatDegNeZeroPred2 K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, coreArithmeticDef_652 K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ coreArithmeticDef_1334 f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def IsLinearRecurrenceEqPred : Prop :=
  IsPolyDerivSeparableExistsPred2 → IsPolyDerivPrimeExistsPred2 → IsAbsLePred12 → IsPrimeSeparableCoeffExistsPred4 →
    IsPrimeSeparableCoeffExistsPred6

def IsLinearRecurrenceEqPred40 : Prop :=
  IsAbsSumLePred30 → IsPrimeAbsProdLePred → IsPrimeSeparableCoeffExistsPred6 → IsLinearRecurrenceEqPred74

def IsLinearRecurrenceEqPred92 : Prop :=
  IsPolyDerivSeparableExistsPred2 → IsPolyDerivPrimeLePred → IsPrimeSeparableCoeffExistsPred2

def IsLinearRecurrenceEqPred94 : Prop :=
  IsLinearRecurrenceEqPred74 → IsPrimeSeparableCoeffExistsPred2 → IsLinearRecurrenceEqPred30

def IsLinearRecurrenceEqPred76 : Prop :=
  IsLinearRecurrenceEqPred74 → IsPolyEqPred2 → IsLinearRecurrenceEqPred12

def IsLinearRecurrenceEqPred166 : Prop :=
  IsLinearRecurrenceEqPred12 → IsLinearRecurrenceEqPred176

end Corollaries.ArtinGaloisNs2296
