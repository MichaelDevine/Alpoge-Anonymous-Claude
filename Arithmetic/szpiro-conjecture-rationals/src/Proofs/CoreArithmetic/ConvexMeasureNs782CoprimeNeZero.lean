module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CardLePred90

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

def IsCoprimeNeZeroPred6 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → wittSubspaceDef_222 A B ≠ 0 →
    0 < (IsConvexMeasureLtPred52 A B).1 ∧ 0 < (IsConvexMeasureLtPred52 A B).2 ∧
    (IsConvexMeasureLtPred52 A B).1.Coprime (IsConvexMeasureLtPred52 A B).2 ∧
    ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2) * convexMeasureDef_674 A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (wittSubspaceDef_222 A B).natAbs ∧
    (IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2) *
      convexMeasureDef_674 A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (wittSubspaceDef_222 A B).natAbs

def IsCoreArithmeticNeZeroPred : Prop :=
  ∀ A B : ℤ, IsPrimeDvdPred4 A B → A ≠ 0 → B ≠ 0 → wittSubspaceDef_222 A B ≠ 0 →
    naturalRadical ((IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2)) *
        convexMeasureDef_674 A B * IsProdLePred18 A B ≤
      abelianHeightsDef_430 * IsProdLePred24 A B * A.natAbs * B.natAbs

def IsCoreArithmeticEqPred718 : Prop := IsCoprimeNeZeroPred6 → IsCoreArithmeticNeZeroPred

def IsCoreArithmeticNeZeroPred20 : Prop :=
  ∀ A B : ℤ, IsPrimeDvdPred4 A B → A ≠ 0 → B ≠ 0 → wittSubspaceDef_222 A B ≠ 0 →
    (naturalRadical ((IsConvexMeasureLtPred52 A B).1 * (IsConvexMeasureLtPred52 A B).2 * ((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2)) :
        ℝ) * IsProdLePred18 A B ≤
      abelianHeightsDef_430 * IsProdLePred24 A B * (((IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2 : ℕ) : ℝ) *
        (artin_galois_eq_lem_3504 A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (IsConvexMeasureLtPred52 A B).1 + (IsConvexMeasureLtPred52 A B).2 ≤ 31 * artin_galois_eq_lem_3504 A B

def IsCoreArithmeticEqPred1660 : Prop := IsCoprimeNeZeroPred6 → IsCoreArithmeticNeZeroPred → IsCoreArithmeticNeZeroPred20

def IsCoprimeLePred8 (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (naturalRadical (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def IsCoreArithmeticEqPred1596 : Prop := ∀ K : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K → IsCoprimeLePred8 K

def IsMvpolyPolyCardNeZeroPred2 : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, IsPrimeDvdPred4 q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      IsConvexMeasureLtPred52 q.1 q.2 = (a, b) ∧ IsProdLePred18 q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def IsCoreArithmeticEqPred966 : Prop := IsCoprimeNeZeroPred6 → IsMvpolyPolyCardNeZeroPred2

def IsCardLePred104 : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ coreArithmeticDef_2496 n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def IsCardLePred28 (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsConvexMeasureNeZeroPred6 X Z q.1 q.2 ∧ IsProdLePred18 q.1 q.2 = s) →
    (S.card : ℝ) ≤
      convexMeasureDef_498 K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def IsCoreArithmeticEqPred1984 : Prop :=
  IsCoreArithmeticNeZeroPred20 → IsMvpolyPolyCardNeZeroPred2 → IsCardLePred104 → ∀ K C : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K →
    IsCoprimeLePred8 K → IsCoprimeCardLePred C → IsCardLePred28 K C

def IsCoreArithmeticEqPred1826 : Prop :=
  IsCoreArithmeticNeZeroPred20 → ∀ K C : ℕ → ℕ, IsCoprimeLePred8 K → IsCardLePred28 K C →
    IsCardLePred90 (convexMeasureDef_732 K C)

def IsCardNeZeroPred12 : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsPrimeDvdPred4 q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ convexMeasureDef_114 n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def IsCoreArithmeticEqPred1272 : Prop := IsCardLePred104 → IsCardNeZeroPred12

def CoreArithmeticNs3458 : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (artin_galois_eq_lem_3504 q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def IsCoreArithmeticEqPred2116 : Prop :=
  ∀ C : ℕ → ℕ, IsCardLePred90 C → IsCardNeZeroPred12 → CoreArithmeticNs3458 → IsCardNeZeroPred18 (coreArithmeticDef_2294 C)

def IsCoreArithmeticNeZeroPred18 : Prop :=
  ∀ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 → convexMeasureDef_410 A B ≤ 6912 * artin_galois_eq_lem_3504 A B

def IsCoreArithmeticEqPred1312 : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, IsCardLePred90 C₁ → IsCardNeZeroPred18 C₂ → IsCoreArithmeticNeZeroPred18 →
    IsCardNeZeroPred22 (convexMeasureDef_780 C₁ C₂)

def IsComputableEqPred80 : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (convexMeasureDef_732 K C) ∧ Computable (coreArithmeticDef_2294 (convexMeasureDef_732 K C)) ∧
    Computable (convexMeasureDef_780 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C))) ∧
    Computable (convexMeasureDef_664 (convexMeasureDef_732 K C))

end Corollaries.ConvexMeasureNs782
