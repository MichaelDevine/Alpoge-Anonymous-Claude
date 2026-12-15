module
public import Proofs.ConvexMeasure.ConductorCountNcardAbsLe

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

def IsPrimeIffPred20 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 →
    IsProdLePred24 A B * wittSubspaceDef_476 A B = (wittSubspaceDef_222 A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (wittSubspaceDef_476 A B).factorization p = wittSubspaceDef_744 p A B ∧
      wittSubspaceDef_744 p A B + IsWittSubspaceLtPred6 p A B = padicValDef p A B ∧
      (IsProdLePred24 A B).factorization p = IsWittSubspaceLtPred6 p A B ∧
      (5 ≤ p → (IsWittSubspaceLtPred32 p A B ↔ 1 ≤ wittSubspaceDef_744 p A B))

def IsAbsLePred124 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |wittSubspaceDef_884 n A B| ≤ 1 ∧
    (1 ≤ n → 0 < wittSubspaceDef_886 f n A B ∧ wittSubspaceDef_886 f n A B ≤ n)

def IsPrimeNeZeroPred10 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      wittSubspaceDef_1056 p e A B = wittSubspaceDef_1056 p e A' B' ∧
      (wittSubspaceDef_1056 p e A B ≠ 0 → IsWittSubspaceLtPred12 f p e A B = IsWittSubspaceLtPred12 f p e A' B')

def IsCoreArithmeticNeZeroPred4 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      wittSubspaceDef_884 n A B = wittSubspaceDef_884 n A' B' ∧
      (wittSubspaceDef_884 n A B ≠ 0 → wittSubspaceDef_886 f n A B = wittSubspaceDef_886 f n A' B')

def IsCoreArithmeticEqPred2038 : Prop := IsPrimeNeZeroPred10 → IsCoreArithmeticNeZeroPred4

def IsCardNeZeroPred26 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → wittSubspaceDef_884 n A B ≠ 0 → n ∣ 36 * (wittSubspaceDef_222 A B).natAbs ^ 3) ∧
    ((36 * (wittSubspaceDef_222 A B).natAbs ^ 3).divisors.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card ≤
      9 * 3 ^ (IsProdLePred24 A B).primeFactors.card

def IsCoreArithmeticEqPred2578 : Prop := IsPrimeIffPred20 → SumProdStruct12 → IsCardNeZeroPred26

def IsAbsSumNeZeroPred10 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), wittSubspaceDef_222 A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (wittSubspaceDef_222 A B).natAbs ^ 3).divisors,
        (wittSubspaceDef_884 n A B : ℝ) * φ (wittSubspaceDef_886 f n A B) =
      wittSubspaceDef_934 (IsPrimeDvdPred4 A B) *
        φ (((|wittSubspaceDef_222 A B| : ℤ) : ℝ) / wittSubspaceDef_542 f A B)

def IsCoreArithmeticEqPred1022 : Prop := IsPrimeIffPred20 → SumProdStruct12 → IsAbsSumNeZeroPred10

def IsCardAbsSumNeZeroPred : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 →
    |wittSubspaceDef_934 (IsPrimeDvdPred4 A B ∧ (wittSubspaceDef_542 f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, IsAbsLePred176 f X n A B| ≤
      wittSubspaceDef_934 (IsAbsExistsPred336 f X Y A B) * (9 * 3 ^ (IsProdLePred24 A B).primeFactors.card)

def IsCoreArithmeticEqPred1402 : Prop :=
  IsAbsSumNeZeroPred10 → IsCardNeZeroPred26 → IsAbsLePred124 → IsCardAbsSumNeZeroPred

def IsCoreArithmeticExistsPred426 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ IsPrimeDvdPred4 A' B'

def IsCoreArithmeticNeZeroPred42 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → IsPrimeDvdPred4 A' B' →
    wittSubspaceDef_222 A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      wittSubspaceDef_884 n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * wittSubspaceDef_476 A' B' ^ 3 ∧
      wittSubspaceDef_886 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ wittSubspaceDef_476 A' B'

def IsCoreArithmeticEqPred1550 : Prop := IsPrimeIffPred20 → IsCoreArithmeticNeZeroPred42

def IsCardExistsPred106 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, IsAbsExistsPred336 f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      IsPrimeDvdPred4 A' B' ∧ wittSubspaceDef_222 A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * IsProdLePred24 A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (wittSubspaceDef_476 A' B' : ℝ) ^ 3 ∧
      (IsProdLePred24 A B).primeFactors.card ≤
        (d * IsProdLePred24 A' B').primeFactors.card

def IsCoreArithmeticEqPred1742 : Prop :=
  IsCoreArithmeticExistsPred426 → IsCoreArithmeticNeZeroPred42 → IsPrimeIffPred20 → IsCardExistsPred106

def IsCardNeZeroPred24 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X ∧ T < wittSubspaceDef_476 q.1 q.2) →
    (S.card : ℝ) ≤ convexMeasureDef_114 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def IsCoreArithmeticEqPred2850 : Prop :=
  IsPrimeIffPred20 → IsCardNeZeroPred12 → ∀ C₁ C₂ : ℕ → ℕ, IsCardLePred90 C₁ → IsCardNeZeroPred18 C₂ →
    IsCardNeZeroPred24 C₁ C₂

def IsCardLePred32 (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsAbsExistsPred336 f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      wittSubspaceDef_572 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def IsCoreArithmeticEqPred1108 : Prop :=
  IsCardExistsPred106 → ∀ C₁ C₂ : ℕ → ℕ, IsCardNeZeroPred24 C₁ C₂ → IsCardLePred32 C₁ C₂

def IsCardLePred6 : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, IsAbsExistsPred336 f X Y A B →
    (3 : ℝ) ^ (IsProdLePred24 A B).primeFactors.card ≤
      (coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def IsCoreArithmeticEqPred294 : Prop := IsCardExistsPred106 → IsCardLePred104 → IsCardLePred6

def IsCardAbsNeZeroPred4 (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (convexMeasureDef_114 n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def IsCoreArithmeticEqPred2204 : Prop := IsCardNeZeroPred12 → ∀ C : ℕ → ℕ, IsCardLePred90 C → IsCardAbsNeZeroPred4 C

def IsAbsSumNeZeroPred2 : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, wittSubspaceDef_222 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, IsAbsLePred176 f X n q.1 q.2 - wittSubspaceDef_256 * wittSubspaceDef_632 f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def IsCoreArithmeticEqPred260 : Prop := NcardAbsStruct2 → IsCoreArithmeticNeZeroPred4 → IsAbsLePred124 → IsAbsSumNeZeroPred2

def IsCardAbsSumIffPred (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsWittSubspaceNeZeroPred30 f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ IsAbsNeZeroPred46 f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          wittSubspaceDef_256 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, wittSubspaceDef_632 f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (coreArithmeticDef_2496 n : ℝ) ^ 2 * wittSubspaceDef_572 C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def IsCoreArithmeticEqPred888 : Prop :=
  IsCardAbsSumNeZeroPred → IsAbsSumNeZeroPred2 → IsConvexMeasureEqPred52 → IsCardLePred6 →
    ∀ C₁ C₂ : ℕ → ℕ, IsCardLePred32 C₁ C₂ → IsCardAbsSumIffPred C₁ C₂

end Corollaries.ConductorCount
