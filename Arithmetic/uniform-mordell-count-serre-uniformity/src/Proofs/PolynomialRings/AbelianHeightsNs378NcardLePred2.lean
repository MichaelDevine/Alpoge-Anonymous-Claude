module
public import Proofs.PolynomialRings.WittSubspaceNs402DefsEuclidNcardExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField IsDedekindDomain Module Real AbcStatement
open Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

def IsNcardLePred2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
    ht z ≤ ht (tensorLiouvilleDef_8 a b c z) + 4 * (1 + ht a + ht b + ht c)

def PolynomialRingsStruct308 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
    a ≠ b → a ≠ c → b ≠ c → Set.InjOn (tensorLiouvilleDef_8 a b c) {c}ᶜ ∧
      (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
        tensorLiouvilleDef_8 (tensorLiouvilleDef_8 a b c a') (tensorLiouvilleDef_8 a b c b') (tensorLiouvilleDef_8 a b c c') (tensorLiouvilleDef_8 a b c z) =
          tensorLiouvilleDef_8 a' b' c' z) ∧
      (a ∈ S → b ∈ S → c ∈ S → IsPolynomialRingsExistsPred344 σ S → IsPolynomialRingsExistsPred344 σ (tensorLiouvilleDef_8 a b c '' (S \ {c}))) ∧
      ∀ B, IsNcardAbsEqZeroPred4 σ S B → IsNcardAbsEqZeroPred4 σ (tensorLiouvilleDef_8 a b c '' (S \ {c})) B

def PolynomialRingsStruct282 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), house x ≤ Height.mulHeight₁ x ∧
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : K) * x) ∧ (D : ℝ) ≤ Height.mulHeight₁ x

def MvpolyPolyCoeffStruct66 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (P : MvPolynomial (Fin 2) ℤ) (a : ℕ) (L : ℝ) (z w : K),
    1 ≤ L → (∀ i, P.degreeOf i ≤ a) → (∀ μ, |(P.coeff μ : ℝ)| ≤ L) →
      ht (MvPolynomial.aeval ![z, w] P) ≤ a * (ht z + ht w) + log (((a : ℝ) + 1) ^ 2 * L)

def IsMvpolyPolyFinrankExistsPred58 : Prop :=
  ∀ a M : ℕ, 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
      ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧
        (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
        ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 12 * a * (ht z + J) + (4 * a + 1)

def IsPolynomialRingsEqPred1690 : Prop := PolynomialRingsStruct282 → MvpolyPolyCoeffStruct66 → IsMvpolyPolyFinrankExistsPred58

def DiscrFinrankAbsStruct6 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), finrank ℚ K = 2 → (∀ q : ℚ, x ≠ q) →
    log |(discr K : ℝ)| ≤ 8 * ht x + 2

def IsPolynomialRingsEqPred1188 : Prop := PolynomialRingsStruct282 → DiscrFinrankAbsStruct6

def polynomialRingsDef_690 (j : ℕ) : ℕ := 30 * 9 ^ (7 * j)

def IsFinrankNcardAbsLePred6 : Prop :=
  ∀ (j : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
    {z : K | ht z ≤ j}.encard ≤ polynomialRingsDef_690 j

def IsPolynomialRingsEqPred688 : Prop := PolynomialRingsStruct282 → IsFinrankNcardAbsLePred6

def MvpolyPolyDiscrStruct6 (N k d t n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, IsPrimeSpectrumInjNeZeroPred e →
    ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → MvPolynomial.eval x G ≠ 0 →
        ∑ i, logHeightFinrankDef (abelianHeightsDef_388 e (x i)) ≤ IsPrimeSpectrumIdealNormIdealExistsPred e x +
          1 / ((t : ℝ) + 1) * logHeightFinrankDef (sumDef_458 e x) + (log |(discr L : ℝ)| / d + C)

def IsPolynomialRingsExistsPred212 : Prop :=
  IsMvpolyPolyIdealExistsPred134 abelianHeightsDef_684 → ∀ N k d t : ℕ, ∃ n C : ℕ, MvpolyPolyDiscrStruct6 N k d t n C

def SumStruct166 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N k : ℕ) (e e' : Fin N → L) (x : Fin k → L),
    IsPrimeSpectrumInjNeZeroPred e → IsPrimeSpectrumInjNeZeroPred e' → (∀ i a, x i ≠ e a) →
      IsPrimeSpectrumIdealNormIdealExistsPred e x ≤ primeSpectrumIdealNormIdealDef_16 e + primeSpectrumIdealNormIdealDef_16 e' +
          ∑ i, (logHeightFinrankDef (abelianHeightsDef_388 e (x i)) - matrixLinearDef_792 e e' (x i)) ∧
        logHeightFinrankDef (sumDef_458 e x) ≤ sumDef_416 e + ∑ i, ht (x i)

def PolynomialRingsStruct228 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L), IsPrimeSpectrumInjNeZeroPred e →
    primeSpectrumIdealNormIdealDef_16 e ≤ (4 * N + 2) * sumDef_416 e + 2 * N ^ 2

def IsDiscrFinrankNcardExistsPred (M d t R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e e' : Fin M → K) (T : Set K), finrank ℚ K = d →
    IsPrimeSpectrumInjNeZeroPred e → IsPrimeSpectrumInjNeZeroPred e' → R < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      matrixLinearDef_792 e e' x ≤ 1 / ((t : ℝ) + 1) *
        (ht x + sumDef_416 e + sumDef_416 e' + log |(discr K : ℝ)|) + C

def IsPolynomialRingsEqPred1332 : Prop :=
  SumStruct166 → PolynomialRingsStruct228 → ∀ M d t n C : ℕ,
    MvpolyPolyDiscrStruct6 M ((4 * M + 3) * (t + 1)) d t n C →
      IsDiscrFinrankNcardExistsPred M d t (n + M) (4 * M ^ 2 + C)

def MvpolyPolyFinrankStruct10 (B M n R C : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (e : Fin M → K) (J : ℝ),
    finrank ℚ K = 2 → IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → IsPrimeSpectrumInjNeZeroPred e → (∀ i, e i ∈ S) →
      1 ≤ J → (∀ i, ht (e i) ≤ J) →
        ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
          {z ∈ S | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧
            ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              ht (tensorLiouvilleDef_8 (e a) (e b) (e c) z) ≤ (ht z + J) / 68 + C)}.encard ≤ R

def IsPolynomialRingsLePred12 : Prop :=
  IsMvpolyPolyFinrankExistsPred58 → MvpolyPolyStruct198 → PolynomialRingsStruct28 → DiscrFinrankAbsStruct6 → ∀ B m t R C : ℕ,
    B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 → IsDiscrFinrankNcardExistsPred (m ^ 2) 2 t R C →
      MvpolyPolyFinrankStruct10 B (m ^ 2) (2 * m) R (C + 10)

def IsMvpolyPolyFinrankExistsPred54 (B n N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → N < S.encard →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
        (∀ i, P.degreeOf i ≤ n) ∧
        {z ∈ tensorLiouvilleDef_8 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def polynomialRingsDef_864 (M R C : ℕ) : ℕ := R + M ^ 4 + polynomialRingsDef_690 (138 * C + 136) + M + 3

def IsPolynomialRingsEqPred1630 : Prop :=
  IsNcardLePred2 → PolynomialRingsStruct308 → IsFinrankNcardAbsLePred6 → ∀ B M n R C : ℕ,
    MvpolyPolyFinrankStruct10 B M n R C → IsMvpolyPolyFinrankExistsPred54 B n (polynomialRingsDef_864 M R C)

end Corollaries.AbelianHeightsNs378
