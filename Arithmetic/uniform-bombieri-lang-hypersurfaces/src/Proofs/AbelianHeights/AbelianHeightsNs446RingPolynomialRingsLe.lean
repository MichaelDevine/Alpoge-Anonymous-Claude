import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446

open Polynomial WeierstrassCurve.Affine

noncomputable section

section CoreArithmeticNs2430

variable {towerBound : Type*} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound]

def f (l : towerBound) : towerBound[X] := X * (X - 1) * (X - Polynomial.C l)

def polynomial_rings_le_lem_2 (l : towerBound) : towerBound := -(1 + l)

def CoreArithmeticNs2748 (l : towerBound) : WeierstrassCurve towerBound := { a₁ := 0, a₂ := polynomial_rings_le_lem_2 l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero towerBound] [DecidableEq towerBound] in
theorem abelian_heights_ne_zero_lem_262 {l : towerBound} (hl : l ≠ 0) : (CoreArithmeticNs2748 l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, CoreArithmeticNs2748], Or.inl ?_⟩
  simpa [CoreArithmeticNs2748] using hl

def absDef_32 (l : towerBound) (hl : l ≠ 0) : (CoreArithmeticNs2748 l).toAffine.Point := .some 0 0 (abelian_heights_ne_zero_lem_262 hl)

def wittSubspaceDef_1026 {W : WeierstrassCurve.Affine towerBound} : W.Point → towerBound
  | .zero => 0
  | .some x _ _ => x

variable (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)

abbrev abelianHeightsDef_522 : Set (CoreArithmeticNs2748 l).toAffine.Point := (C : Set (CoreArithmeticNs2748 l).toAffine.Point) \ {0}

def nat_deg_exists_lem : ℕ := Nat.card C

def matrixLinearDef_1608 : towerBound := ∑ᶠ T ∈ abelianHeightsDef_522 l C, wittSubspaceDef_1026 T

def sf : towerBound := ∑ᶠ T ∈ abelianHeightsDef_522 l C, (f l).eval (wittSubspaceDef_1026 T)

def CoreArithmeticNs3878 : towerBound[X] := ∏ᶠ T ∈ abelianHeightsDef_522 l C, (X - Polynomial.C (wittSubspaceDef_1026 T))

def derivDef_24 (z : RatFunc towerBound) : RatFunc towerBound :=
  algebraMap towerBound[X] (RatFunc towerBound) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap towerBound[X] (RatFunc towerBound) z.denom) ^ 2

def MatrixLinearNs596 : RatFunc towerBound :=
  algebraMap towerBound[X] (RatFunc towerBound) (derivative (CoreArithmeticNs3878 l C)) /
    ((nat_deg_exists_lem l C : RatFunc towerBound) * algebraMap towerBound[X] (RatFunc towerBound) (CoreArithmeticNs3878 l C))

def M (z : RatFunc towerBound) : RatFunc towerBound :=
  algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) * z +
    2 * algebraMap towerBound[X] (RatFunc towerBound) (f l) * derivDef_24 z

def lin_indep_iff_of_mvpoly_poly_lem : towerBound := ∑ᶠ T ∈ abelianHeightsDef_522 l C, (derivative (f l)).eval (wittSubspaceDef_1026 T)

def matrix_linear_iff_of_mvpoly_poly_lem_2 : towerBound :=
  ∑ᶠ T ∈ abelianHeightsDef_522 l C, (2 * (f l).eval (wittSubspaceDef_1026 T) + wittSubspaceDef_1026 T * (derivative (f l)).eval (wittSubspaceDef_1026 T))

def g : towerBound[X] :=
  X ^ 3 + Polynomial.C (polynomial_rings_le_lem_2 l) * X ^ 2 + Polynomial.C (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) * X +
    Polynomial.C (-4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)

def polyDef_88 : towerBound[X] :=
  (g l C).comp (Polynomial.C (nat_deg_exists_lem l C : towerBound) * X - Polynomial.C (polynomial_rings_le_lem_2 l / 3)) *
    Polynomial.C (1 / (nat_deg_exists_lem l C : towerBound) ^ 3)

def Q : towerBound := (polynomial_rings_le_lem_2 l ^ 2 - 3 * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C)) / (9 * (nat_deg_exists_lem l C : towerBound) ^ 2)

def R : towerBound :=
  (2 * polynomial_rings_le_lem_2 l ^ 3 / 27 - polynomial_rings_le_lem_2 l * (l - 5 * lin_indep_iff_of_mvpoly_poly_lem l C) / 3 + (-4 * polynomial_rings_le_lem_2 l * lin_indep_iff_of_mvpoly_poly_lem l C - 7 * matrix_linear_iff_of_mvpoly_poly_lem_2 l C)) /
    (2 * (nat_deg_exists_lem l C : towerBound) ^ 3)

def p : towerBound := (polynomial_rings_le_lem_2 l / 3 - matrixLinearDef_1608 l C) / (nat_deg_exists_lem l C : towerBound)

def P : towerBound := p l C + l

def a : towerBound := 1 / (2 * l * (l - 1))

def derivCoeffSumDef : Fin 5 → towerBound := ![l, a l, P l C, Q l C, R l C]

theorem poly_eq_lem_358 (hn : (nat_deg_exists_lem l C : towerBound) ≠ 0) :
    polyDef_88 l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite towerBound := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [polyDef_88, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero towerBound] [DecidableEq towerBound] in
theorem deriv_eq_lem_84 (q : towerBound[X]) :
    derivDef_24 (algebraMap towerBound[X] (RatFunc towerBound) q) = algebraMap towerBound[X] (RatFunc towerBound) (derivative q) := by
  simp [derivDef_24, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end CoreArithmeticNs2430

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev LinearRecurrenceStruct16 : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := LinearRecurrenceStruct16 ℤ

def abelianHeightsDef_498 : LinearRecurrenceStruct16 k := X 0
def abelianHeightsDef_204 : LinearRecurrenceStruct16 k := X 1
def abelianHeightsDef_604 : LinearRecurrenceStruct16 k := X 2
def abelianHeightsDef_854 : LinearRecurrenceStruct16 k := X 3
def abelianHeightsDef_766 : LinearRecurrenceStruct16 k := X 4

def e : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k) :=
  (abelianHeightsDef_604 k ^ 2 - abelianHeightsDef_854 k) • pderiv 2 + (4 * (abelianHeightsDef_604 k * abelianHeightsDef_854 k - abelianHeightsDef_766 k)) • pderiv 3 +
    (6 * (abelianHeightsDef_604 k * abelianHeightsDef_766 k - abelianHeightsDef_854 k ^ 2)) • pderiv 4

def h : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k) :=
  (2 * abelianHeightsDef_604 k) • pderiv 2 + (4 * abelianHeightsDef_854 k) • pderiv 3 + (6 * abelianHeightsDef_766 k) • pderiv 4

def artin_galois_prop_of_ideal_lem_22 : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k) := pderiv 2

def abelianHeightsDef_244 : LinearRecurrenceStruct16 k := abelianHeightsDef_204 k * abelianHeightsDef_498 k * (abelianHeightsDef_498 k - 1)

def D : Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k) :=
  pderiv 0 - (2 * abelianHeightsDef_204 k ^ 2 * (2 * abelianHeightsDef_498 k - 1)) • pderiv 1 + abelianHeightsDef_204 k • e k + abelianHeightsDef_244 k • artin_galois_prop_of_ideal_lem_22 k

def abelianHeightsDef_526 : LinearRecurrenceStruct16 k := 2 * abelianHeightsDef_498 k * (abelianHeightsDef_498 k - 1) * abelianHeightsDef_204 k - 1

def MatrixLinearNs90 : LinearRecurrenceStruct16 k := abelianHeightsDef_854 k ^ 3 - abelianHeightsDef_766 k ^ 2

def CoreArithmeticNs3170 {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (abelianHeightsDef_526 ℤ) = 0 ∧ aeval y (MatrixLinearNs90 ℤ) ≠ 0

theorem deriv_eq_lem_392 : D k (abelianHeightsDef_498 k) = 1 := by
  simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_244, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, pderiv_X]

theorem deriv_eq_lem_672 : D k (abelianHeightsDef_204 k) = -(2 * abelianHeightsDef_204 k ^ 2 * (2 * abelianHeightsDef_498 k - 1)) := by
  simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_244, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, pderiv_X]

theorem deriv_eq_lem_564 : D k (abelianHeightsDef_604 k) = abelianHeightsDef_204 k * (abelianHeightsDef_604 k ^ 2 - abelianHeightsDef_854 k) + abelianHeightsDef_244 k := by
  simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, pderiv_X]

theorem deriv_eq_lem_470 : D k (abelianHeightsDef_854 k) = abelianHeightsDef_204 k * (4 * (abelianHeightsDef_604 k * abelianHeightsDef_854 k - abelianHeightsDef_766 k)) := by
  simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_244, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, pderiv_X]

theorem deriv_eq_lem_804 : D k (abelianHeightsDef_766 k) = abelianHeightsDef_204 k * (6 * (abelianHeightsDef_604 k * abelianHeightsDef_766 k - abelianHeightsDef_854 k ^ 2)) := by
  simp [D, e, artin_galois_prop_of_ideal_lem_22, abelianHeightsDef_244, abelianHeightsDef_498, abelianHeightsDef_204, abelianHeightsDef_604, abelianHeightsDef_854, abelianHeightsDef_766, pderiv_X]

end Ring

end

end AbelianHeightsNs446
