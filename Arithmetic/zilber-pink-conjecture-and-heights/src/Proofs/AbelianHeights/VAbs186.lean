import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_hyp_34454

variable {towerBound : Type*} [Field towerBound] [DecidableEq towerBound]

def absDef_186 {W : WeierstrassCurve.Affine towerBound} : W.Point → towerBound
  | .zero => 0
  | .some _ y _ => y

variable (l : towerBound) (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point)

def zmodDef_102 : RatFunc towerBound :=
  RatFunc.X + ∑ᶠ T ∈ abelianHeightsDef_522 l C,
    (algebraMap towerBound (RatFunc towerBound) ((derivative (f l)).eval (wittSubspaceDef_1026 T)) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) +
      2 * algebraMap towerBound (RatFunc towerBound) ((f l).eval (wittSubspaceDef_1026 T)) /
        (RatFunc.X - algebraMap towerBound (RatFunc towerBound) (wittSubspaceDef_1026 T)) ^ 2)

def abelianHeightsDef_156 : RatFunc towerBound :=
  (zmodDef_102 l C + algebraMap towerBound (RatFunc towerBound) (polynomial_rings_le_lem_2 l / 3)) / (nat_deg_exists_lem l C : RatFunc towerBound)

def derivDef_14 (ξ : RatFunc towerBound) : RatFunc towerBound :=
  2 * algebraMap towerBound[X] (RatFunc towerBound) (f l) * derivDef_24 ξ -
    algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) * ξ

def artinGaloisDef_1432 : towerBound := l * ∏ᶠ T ∈ abelianHeightsDef_522 l C, l / wittSubspaceDef_1026 T ^ 2

def abelianHeightsDef_836 : Fin 6 → towerBound := ![1, l, a l, P l C, Q l C, R l C]

abbrev complexAnalyticDef_134 (L : Type*) [Field L] [Algebra towerBound L] [DecidableEq L] :
    (CoreArithmeticNs2748 l).toAffine.Point →+ ((CoreArithmeticNs2748 l).toAffine⁄L).Point :=
  Point.baseChange (W' := (CoreArithmeticNs2748 l).toAffine) towerBound L

end h_step_hyp_34454

def IsAbelianHeightsEqPred664 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound)
    (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
    abelianHeightsDef_156 l C = RatFunc.X + algebraMap towerBound (RatFunc towerBound) (p l C) - M l (MatrixLinearNs596 l C)

def IsSumNeZeroPred12 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra towerBound L] [DecidableEq L] (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) →
        RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 S) (zmodDef_102 l C) =
          wittSubspaceDef_1026 S + ∑ᶠ T ∈ abelianHeightsDef_522 l C, (wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L T) - algebraMap towerBound L (wittSubspaceDef_1026 T))

def IsSumNeZeroPred22 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra towerBound L] [DecidableEq L] (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) →
        absDef_186 S * RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 S) (derivDef_24 (zmodDef_102 l C)) =
          ∑ᶠ T ∈ (C : Set (CoreArithmeticNs2748 l).toAffine.Point), absDef_186 (S + complexAnalyticDef_134 l L T)

def IsAbelianHeightsNeZeroPred14 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra towerBound L] [DecidableEq L] (S : ((CoreArithmeticNs2748 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ complexAnalyticDef_134 l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L U)) (zmodDef_102 l C) =
            RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 S) (zmodDef_102 l C) ∧
          absDef_186 (S + complexAnalyticDef_134 l L U) *
                   RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 (S + complexAnalyticDef_134 l L U)) (derivDef_24 (zmodDef_102 l C)) =
            absDef_186 S * RatFunc.eval (algebraMap towerBound L) (wittSubspaceDef_1026 S) (derivDef_24 (zmodDef_102 l C))

def IsAbelianHeightsNeZeroPred58 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      algebraMap towerBound[X] (RatFunc towerBound) (f l) * derivDef_24 (zmodDef_102 l C) ^ 2 = aeval (zmodDef_102 l C) (g l C)

def IsAbelianHeightsNeZeroPred18 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      algebraMap towerBound[X] (RatFunc towerBound) (f l) * derivDef_24 (abelianHeightsDef_156 l C) ^ 2 =
        (nat_deg_exists_lem l C : RatFunc towerBound) * aeval (abelianHeightsDef_156 l C) (polyDef_88 l C)

def IsAbelianHeightsEqPred732 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] (l : towerBound) (ξ : RatFunc towerBound),
    derivDef_14 l ξ = algebraMap towerBound[X] (RatFunc towerBound) (f l) * M l (ξ / algebraMap towerBound[X] (RatFunc towerBound) (f l))

def IsAbelianHeightsNeZeroPred64 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc towerBound) (α β : towerBound),
      M l z = algebraMap towerBound (RatFunc towerBound) α + algebraMap towerBound (RatFunc towerBound) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def IsMvpolyPolyNeZeroPred48 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] (δ : Derivation ℤ towerBound towerBound), δ l = 1 →
      ∀ i : Fin 5, δ (derivCoeffSumDef l C i) = MvPolynomial.aeval (derivCoeffSumDef l C) (D ℤ (MvPolynomial.X i))

def CoreArithmeticNs3086 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C] [Finite C'],
      nat_deg_exists_lem l C = nat_deg_exists_lem l C' → derivCoeffSumDef l C = derivCoeffSumDef l C' → C = C'

def MatrixLinearNs848 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (derivCoeffSumDef l C) (MatrixLinearNs90 ℤ) ≠ 0

def IsAbelianHeightsNeZeroPred20 : Prop :=
  ∀ (towerBound : Type) [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C], CoreArithmeticNs3170 (derivCoeffSumDef l C)

def LogHeightFinrankLogStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C],
      Height.logHeight (abelianHeightsDef_836 l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * affineHeight l + 25 * Real.log (6 * (nat_deg_exists_lem l C : ℝ))

def LogStruct24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (CoreArithmeticNs2748 l).toAffine.Point) [Finite C], absDef_32 l hl ∉ C →
      affineHeight (artinGaloisDef_1432 l C) ≤ 2 * affineHeight l + 20 * Real.log (2 * (nat_deg_exists_lem l C : ℝ))

end

end AbelianHeightsNs446.V
