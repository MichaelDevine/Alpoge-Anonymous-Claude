module
public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyPrime

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real Filter Topology

def IsSeparableLePred6 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    IsAbsExistsPred62 f k

def IsLinearRecurrenceEqPred186 : Prop := IsSeparableNatDegAbsExistsPred8 → IsSeparableLePred6

def IsPrimeSeparableIffPred4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < primeProdDef_2 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def IsPrimeSeparableAbsExistsPred4 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | IsMvpolyPolyPrimeNeZeroPred k (f.eval m)}.Infinite

def IsLinearRecurrenceEqPred52 : Prop := IsSeparableNatDegAbsExistsPred8 → IsPrimeSeparableAbsExistsPred4

open scoped Classical in
def IsCardAbsExistsPred : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def IsPolynomialRingsEqPred1162 : Prop := IsSeparableNatDegAbsExistsPred8 → IsCardAbsExistsPred

def IsMvpolyPolyLePred86 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → IsMvpolyPolyAbsExistsPred46 F k

def IsLinearRecurrenceEqPred238 : Prop := IsSeparableExistsPred14 → IsMvpolyPolyLePred86

def IsMvpolyPolyTendstoEqPred : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => mvpolyPolyPrimeDef_22 F k z) atTop (𝓝 (mvpolyPolyMvpolyDef_222 F k))

def IsMvpolyPolyPrimeMemPred2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * mvpolyPolyPrimeDef_22 F k z

open scoped Classical in
def IsCardAbsIffPred6 : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def IsMvpolyPolyLePred56 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → IsMvpolyPolyMvpolyExistsPred14 F → IsMvpolyPolyAbsExistsPred46 F k

def IsLinearRecurrenceEqPred86 : Prop :=
  IsMvpolyPolyTendstoEqPred → IsMvpolyPolyPrimeMemPred2 → IsCardAbsIffPred6 → IsMvpolyPolyLePred56

def PolyDerivSeparableStruct2 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def IsPolyDerivPrimeLePred : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      absDef_74 f (p ^ k) ≤ f.natDegree

open scoped Classical in
def IsPolyDerivPrimeExistsPred2 : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def IsPolynomialRingsEqPred294 : Prop := IsPolyDerivPrimeLePred → IsPolyDerivPrimeExistsPred2

def IsAbsLePred12 : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def IsPrimeSeparableAbsExistsPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def IsLinearRecurrenceEqPred58 : Prop := IsSeparableNatDegAbsExistsPred8 → IsPrimeSeparableAbsExistsPred

def IsSeparableEqPred : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → IsPrimeAbsExistsPred4 f

def IsLinearRecurrenceEqPred114 : Prop :=
  PolyDerivSeparableStruct2 → IsPolyDerivPrimeExistsPred2 → IsAbsLePred12 → IsPrimeSeparableAbsExistsPred → IsSeparableEqPred

def IsLinearRecurrenceLePred14 : Prop :=
  ∀ f : ℤ[X], (IsPrimeAbsExistsPred4 f → IsMvpolyPolyMvpolyExistsPred14 (mvpolyPolyDef_708 f)) ∧
    ∀ k : ℕ, 1 ≤ k → IsMvpolyPolyAbsExistsPred46 (mvpolyPolyDef_708 f) k → IsAbsExistsPred62 f k

def IsLinearRecurrenceEqPred178 : Prop :=
  PolyDerivSeparableStruct2 → IsPolyDerivPrimeLePred → IsPrimeSeparableIffPred4

def IsPolyEqPred2 : Prop := primeProdDef_2 X 2 = 6 / π ^ 2

def IsLinearRecurrenceEqPred146 : Prop :=
  IsMvpolyPolyLePred56 → IsLinearRecurrenceLePred14 → IsSeparableEqPred → IsSeparableLePred6

def IsLinearRecurrenceEqPred216 : Prop :=
  IsSeparableLePred6 → IsPrimeSeparableIffPred4 → IsPrimeSeparableAbsExistsPred4

def IsLinearRecurrenceEqPred84 : Prop :=
  IsSeparableLePred6 → IsPolyEqPred2 → IsCardAbsExistsPred

end Corollaries.ArtinGaloisNs2296
