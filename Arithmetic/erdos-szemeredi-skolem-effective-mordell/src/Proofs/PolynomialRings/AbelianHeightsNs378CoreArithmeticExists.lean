module
public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
public import Proofs.ArtinGalois.AbelianHeightsNs378DerivStruct10

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Polynomial
open Corollaries.Curves Corollaries.WittSubspaceNs402

def IsCoreArithmeticExistsPred336 : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, DegreeLe G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def MvpolyPolyDegStruct6 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ DegreeLe G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def IrredNcardAbsStruct : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → DegreeLe Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → DegreeLe G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def IsPolynomialRingsEqPred1070 : Prop := IsCoreArithmeticExistsPred336 → IrredNcardAbsStruct

def IsFinrankNcardLePred (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    IsPolynomialRingsExistsPred344 σ S → IsNcardAbsEqZeroPred4 σ S B → S.encard ≤ N

def IsPolynomialRingsEqPred1360 : Prop :=
  PolynomialRingsStruct308 → IsCoreArithmeticExistsPred336 → MvpolyPolyDegStruct6 → IrredNcardAbsStruct → ∀ B n N N' : ℕ, IsMvpolyPolyFinrankExistsPred54 B n N →
    IsPolyFinrankIrredEqZeroPred n 2 N' → IsFinrankNcardLePred B (N + 2 * n * (B + N') + 1)

def IsNcardNatDegLePred (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (absPolyDef 2 f).encard ≤ B

def IsNcardAbsNeZeroPred4 (B : ℕ) : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def IsPolynomialRingsEqPred1310 : Prop := ∀ B : ℕ, IsNcardNatDegLePred B → IsNcardAbsNeZeroPred4 B

def IsNcardExistsPred14 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, IsNormExistsPred32 S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def IsPolynomialRingsEqPred1176 : Prop := ∀ B : ℕ, IsNcardAbsNeZeroPred4 B → IsNcardExistsPred14 (B + 1)

def IsNcardExistsPred42 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, IsNormExistsPred32 S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def IsPolynomialRingsEqPred874 : Prop := ∀ B : ℕ, IsNcardExistsPred14 B → IsNcardExistsPred42 (B + 1)

def IsPolynomialRingsNeZeroPred42 : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def FinrankStruct86 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def IsNcardExistsPred24 (N : ℕ) : Prop :=
  ∀ S : Set ℂ, IsNormExistsPred32 S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def IsPolynomialRingsEqPred584 : Prop :=
  IsAbelianHeightsExistsPred156 → IsSqrtExistsPred18 → FinrankStruct86 → IsPolynomialRingsNeZeroPred42 → ∀ B N : ℕ,
    IsFinrankNcardLePred B N → IsNcardExistsPred42 B → IsNcardExistsPred24 (B + N + 1)

def CoreArithmeticNs3686 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def IsPolynomialRingsEqPred1648 : Prop := ∀ N : ℕ, IsNcardExistsPred24 N → CoreArithmeticNs3686 N

def CoreArithmeticNs2032 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def IsPolynomialRingsLePred74 : Prop :=
  ∀ N : ℕ, CoreArithmeticNs3686 N → CoreArithmeticNs2032 (N + 7)

end Corollaries.AbelianHeightsNs378
