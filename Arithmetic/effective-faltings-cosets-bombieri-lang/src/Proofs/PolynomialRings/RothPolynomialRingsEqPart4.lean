module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def polynomial_rings_eq_of_mvpoly_poly_lem_288 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def PolynomialRingsNs2010 (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def abelianHeightsDef_156 (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def mvpolyPolySqrtDef (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure Data2 (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  core_arithmetic_eq_of_prime_lem_4 : Nat.Coprime a b
  matrix_linear_mem_of_mvpoly_poly_lem_134 : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  polynomial_rings_prop_of_prime_lem_38 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  mvpoly_poly_ideal_eq_zero_lem_18 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def ConvexMeasureNs48 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y ≠ 0 → C0 + C1 * Real.log (PolynomialRingsNs2010 Φ) ≤ Real.log (abelianHeightsDef_156 a b x y) →
    abelianHeightsDef_156 a b x y ^ ((δ : ℝ) - mvpolyPolySqrtDef a b δ - β) < |(polynomial_rings_eq_of_mvpoly_poly_lem_288 Φ x y : ℝ)|

def IsMvpolyPolyExistsPred10 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - mvpolyPolySqrtDef a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ConvexMeasureNs48 a b δ β C0 C1 Φ

def IsMvpolyPolyExistsPred164 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - mvpolyPolySqrtDef a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ → ∃ C0 : ℝ, ConvexMeasureNs48 a b δ β C0 0 Φ

def IsMvpolyPolyComputableExistsPred2 : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - mvpolyPolySqrtDef a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
        ConvexMeasureNs48 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def IsMvpolyPolyLePred78 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - mvpolyPolySqrtDef a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, Data2 a b δ Φ →
    ConvexMeasureNs48 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def IsMvpolyPolyLogNeZeroPred (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y ≠ 0 → C0 + C1 * Real.log (PolynomialRingsNs2010 F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y : ℝ)|

def IsPolySqrtExistsPred : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, IsMvpolyPolyLogNeZeroPred d β C0 C1

def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def IsPolyLogSqrtEqZeroPred (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (coefficientNorm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def IsSqrtExistsPred6 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, IsPolyLogSqrtEqZeroPred d β C0 C1

def IsSqrtComputableExistsPred : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      IsMvpolyPolyLogNeZeroPred d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      IsPolyLogSqrtEqZeroPred d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def IsSqrtLePred10 (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    IsMvpolyPolyLogNeZeroPred d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ IsPolyLogSqrtEqZeroPred d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def IsSqrtAbsNePred (β MatrixLinearNs766 : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → MatrixLinearNs766 ≤ abelianHeightsDef_156 2 3 x y → abelianHeightsDef_156 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → MatrixLinearNs766 ≤ abelianHeightsDef_156 2 3 x y →
      abelianHeightsDef_156 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def IsSqrtExistsPred16 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ MatrixLinearNs766 : ℝ, IsSqrtAbsNePred β MatrixLinearNs766

def IsSqrtLePred2 (MatrixLinearNs766 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → IsSqrtAbsNePred (1 / ((n : ℝ) + 1)) (MatrixLinearNs766 n)

def PolynomialRingsNs2176 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def polynomialRingsDef_570 (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def MatrixLinearNs1458 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def ArtinGaloisNs2546 (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem polynomial_rings_eq_lem_5790 (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * MatrixLinearNs1458 c x y ^ 3 - ArtinGaloisNs2546 c x y ^ 2 = 27 * polynomialRingsDef_570 c * PolynomialRingsNs2176 c x y ^ 2 := by
  unfold MatrixLinearNs1458 ArtinGaloisNs2546 polynomialRingsDef_570 PolynomialRingsNs2176; ring

def sqrtDef_4 (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def IsAbsNeZeroPred78 (β MatrixLinearNs766 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), polynomialRingsDef_570 c ≠ 0 → PolynomialRingsNs2176 c x y ≠ 0 → MatrixLinearNs766 ≤ abelianHeightsDef_156 2 3 (MatrixLinearNs1458 c x y) (ArtinGaloisNs2546 c x y) →
    abelianHeightsDef_156 2 3 (MatrixLinearNs1458 c x y) (ArtinGaloisNs2546 c x y) ^ (6 - 2 * sqrtDef_4 β) < 27 * |(polynomialRingsDef_570 c : ℝ)| * (PolynomialRingsNs2176 c x y : ℝ) ^ 2

def IsSqrtExistsPred12 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ MatrixLinearNs766 : ℝ, IsAbsNeZeroPred78 β MatrixLinearNs766

def polynomial_rings_le_lem_24 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def IsAbsNeZeroPred60 (β MatrixLinearNs766 : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → PolynomialRingsNs2176 c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * polynomial_rings_le_lem_24 c * max 1 MatrixLinearNs766 ≤ y →
      (2 * polynomial_rings_le_lem_24 c * y) ^ (-sqrtDef_4 β) / 150 < |α - x / y|

def IsSqrtExistsPred10 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ MatrixLinearNs766 : ℝ, IsAbsNeZeroPred60 β MatrixLinearNs766

def IsWittSubspaceLePred6 (MatrixLinearNs766 : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    IsAbsNeZeroPred78 (1 / ((n : ℝ) + 1)) (MatrixLinearNs766 n) ∧ IsAbsNeZeroPred60 (1 / ((n : ℝ) + 1)) (MatrixLinearNs766 n)

def IsPolynomialRingsEqPred890 : Prop := IsMvpolyPolyExistsPred10 ∧ IsMvpolyPolyExistsPred164 ∧ IsPolySqrtExistsPred ∧ IsSqrtExistsPred6 ∧ IsSqrtExistsPred16 ∧ IsSqrtExistsPred12 ∧ IsSqrtExistsPred10
def IsPolynomialRingsEqPred1254 : Prop := IsMvpolyPolyComputableExistsPred2 ∧ IsSqrtComputableExistsPred

end Arithmetic2.Roth
