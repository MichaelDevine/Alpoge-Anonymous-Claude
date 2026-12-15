module
public import Proofs.AbelianHeights.AbcStatementNaturalRadical

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement MeasureTheory

def wittSubspaceDef_222 (A B : ℤ) : ℤ := 4 * A ^ 3 + 27 * B ^ 2

def IsPrimeDvdPred4 (A B : ℤ) : Prop := ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def IsProdLePred24 (A B : ℤ) : ℕ :=
  ∏ p ∈ (wittSubspaceDef_222 A B).natAbs.primeFactors with 5 ≤ p, if (p : ℤ) ∣ A then p ^ 2 else p

def artin_galois_eq_lem_3504 (A B : ℤ) : ℕ := max (A.natAbs ^ 3) (B.natAbs ^ 2)

def convexMeasureDef_674 (A B : ℤ) : ℕ := Nat.gcd (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)

def convexMeasureDef_626 (A B : ℤ) : ℤ := 4 * A ^ 3 / (convexMeasureDef_674 A B : ℤ)

def convexMeasureDef_720 (A B : ℤ) : ℤ := 27 * B ^ 2 / (convexMeasureDef_674 A B : ℤ)

def convexMeasureDef_356 (A B : ℤ) : ℤ := convexMeasureDef_626 A B + convexMeasureDef_720 A B

def IsConvexMeasureLtPred52 (A B : ℤ) : ℕ × ℕ :=
  if 0 < convexMeasureDef_626 A B then ((convexMeasureDef_626 A B).natAbs, (convexMeasureDef_720 A B).natAbs)
  else if 0 < convexMeasureDef_356 A B then ((convexMeasureDef_356 A B).natAbs, (convexMeasureDef_626 A B).natAbs)
  else ((convexMeasureDef_720 A B).natAbs, (convexMeasureDef_356 A B).natAbs)

def IsProdLePred18 (A B : ℤ) : ℕ :=
  ∏ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors with
    (5 : ℕ) ≤ p ∧ ¬ ((p : ℕ) : ℤ) ∣ convexMeasureDef_626 A B * convexMeasureDef_720 A B * convexMeasureDef_356 A B, p

def convexMeasureDef_296 (A B : ℤ) : ℚ := ((6912 * A ^ 3 : ℤ) : ℚ) / (wittSubspaceDef_222 A B : ℚ)

def convexMeasureDef_410 (A B : ℤ) : ℕ := max (convexMeasureDef_296 A B).num.natAbs (convexMeasureDef_296 A B).den

def IsConvexMeasureNeZeroPred6 (X Z : ℝ) (A B : ℤ) : Prop :=
  IsPrimeDvdPred4 A B ∧ A ≠ 0 ∧ B ≠ 0 ∧ wittSubspaceDef_222 A B ≠ 0 ∧
    (IsProdLePred24 A B : ℝ) ≤ X ∧ Z ≤ (artin_galois_eq_lem_3504 A B : ℝ)

def IsAbsLePred182 (σ : ℤ) (X : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ∧ (σ : ℝ) * (4 * p.1 ^ 3 + 27 * p.2 ^ 2) ≤ X}

def IsAbsLePred96 (σ : ℤ) (X Z : ℝ) : Set (ℝ × ℝ) := {p | p ∈ IsAbsLePred182 σ X ∧ |p.1| ^ 3 ≤ Z}

noncomputable def convexMeasureDef_480 (σ : ℤ) : ℝ := (volume (IsAbsLePred182 σ 1)).toReal

noncomputable def absDef_206 (σ : ℤ) (X a : ℝ) : ℝ :=
  (volume {b : ℝ | (a, b) ∈ IsAbsLePred182 σ X}).toReal

noncomputable def sumDef_466 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 10

def IsAbsLePred184 (σ : ℤ) (X Z : ℝ) : Set (ℤ × ℤ) :=
  {q | 0 < σ * wittSubspaceDef_222 q.1 q.2 ∧ ((σ * wittSubspaceDef_222 q.1 q.2 : ℤ) : ℝ) ≤ X ∧
    ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z}

def IsFinPlaceLogHeightDiscrNeZeroPred (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)

def IsCoprimeCardLePred (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C n * Y * X ^ (1 / ((n : ℝ) + 1))

def IsMvpolyPolyPrimeExistsPred8 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ X Y : ℝ, 2 ≤ X → 1 ≤ Y → ∀ S : Finset (ℕ × ℕ),
    (∀ t ∈ S, 0 < t.1 ∧ 0 < t.2 ∧ t.1.Coprime t.2 ∧ ((t.1 + t.2 : ℕ) : ℝ) ≤ X ∧
      (naturalRadical (t.1 * t.2 * (t.1 + t.2)) : ℝ) ≤ ((t.1 + t.2 : ℕ) : ℝ) * Y) →
    (S.card : ℝ) ≤ C * Y * X ^ η

def abelianHeightsDef_430 : ℕ := 2 ^ 12 * 3 ^ 14

def coreArithmeticDef_2496 (n : ℕ) : ℕ := 2 ^ 2 ^ (n + 1)

def convexMeasureDef_796 (K : ℕ → ℕ) : ℕ := max 2 (K 34 ^ 7 * (31 * abelianHeightsDef_430) ^ 8)

def convexMeasureDef_498 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  36 * abelianHeightsDef_430 * coreArithmeticDef_2496 (80 * n + 79) * C (80 * n + 79) * max 1 (K (80 * n + 79)) *
    convexMeasureDef_796 K

def convexMeasureDef_732 (K C : ℕ → ℕ) (n : ℕ) : ℕ :=
  convexMeasureDef_498 K C n * (1 + abelianHeightsDef_430 * convexMeasureDef_796 K + 36 * (n + 1))

def convexMeasureDef_114 (n : ℕ) : ℕ := 104 * coreArithmeticDef_2496 (3 * n + 2) ^ 3

def coreArithmeticDef_2294 (C : ℕ → ℕ) (n : ℕ) : ℕ := convexMeasureDef_114 n + 9 + C n

def convexMeasureDef_780 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 5 * (C₁ n + C₂ n)

def convexMeasureDef_664 (C : ℕ → ℕ) (n : ℕ) : ℕ := 1044 + C n

end Corollaries.ConvexMeasureNs782
