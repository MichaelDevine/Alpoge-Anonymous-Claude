import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.Weierstrass.WeierstrassDerivationMvpoly4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section h_step_30373

variable {aux_sym_1797 : Type*} [Field aux_sym_1797] [DecidableEq aux_sym_1797]

def aux_sym_3429 {W : WeierstrassCurve.Affine aux_sym_1797} : W.Point → aux_sym_1797
  | .zero => 0
  | .some _ y _ => y

variable (l : aux_sym_1797) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)

def aux_sym_3073 : RatFunc aux_sym_1797 :=
  RatFunc.X + ∑ᶠ T ∈ auxDef_8330 l C,
    (algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((derivative (f l)).eval (aux_sym_10735 T)) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) +
      2 * algebraMap aux_sym_1797 (RatFunc aux_sym_1797) ((f l).eval (aux_sym_10735 T)) /
        (RatFunc.X - algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_sym_10735 T)) ^ 2)

def aux_sym_1849 : RatFunc aux_sym_1797 :=
  (aux_sym_3073 l C + algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (aux_decl_67 l / 3)) / (aux_sym_61 l C : RatFunc aux_sym_1797)

def polyDef_4 (ξ : RatFunc aux_sym_1797) : RatFunc aux_sym_1797 :=
  2 * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) * polyAlgHomDef ξ -
    algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) * ξ

def aux_sym_9676 : aux_sym_1797 := l * ∏ᶠ T ∈ auxDef_8330 l C, l / aux_sym_10735 T ^ 2

def auxDef_13820 : Fin 6 → aux_sym_1797 := ![1, l, a l, P l C, Q l C, R l C]

abbrev aux_sym_10091 (L : Type*) [Field L] [Algebra aux_sym_1797 L] [DecidableEq L] :
    (aux_sym_7379 l).toAffine.Point →+ ((aux_sym_7379 l).toAffine⁄L).Point :=
  Point.baseChange (W' := (aux_sym_7379 l).toAffine) aux_sym_1797 L

end h_step_30373

def algHomDef_158 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
    aux_sym_1849 l C = RatFunc.X + algebraMap aux_sym_1797 (RatFunc aux_sym_1797) (p l C) - M l (aux_sym_2064 l C)

def algHomEvalSumDef : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra aux_sym_1797 L] [DecidableEq L] (S : ((aux_sym_7379 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ aux_sym_10091 l L T) →
        RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 S) (aux_sym_3073 l C) =
          aux_sym_10735 S + ∑ᶠ T ∈ auxDef_8330 l C, (aux_sym_10735 (S + aux_sym_10091 l L T) - algebraMap aux_sym_1797 L (aux_sym_10735 T))

def algHomEvalSumDef_2 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra aux_sym_1797 L] [DecidableEq L] (S : ((aux_sym_7379 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ aux_sym_10091 l L T) →
        aux_sym_3429 S * RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 S) (polyAlgHomDef (aux_sym_3073 l C)) =
          ∑ᶠ T ∈ (C : Set (aux_sym_7379 l).toAffine.Point), aux_sym_3429 (S + aux_sym_10091 l L T)

def algHomEvalDef : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra aux_sym_1797 L] [DecidableEq L] (S : ((aux_sym_7379 l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ aux_sym_10091 l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 (S + aux_sym_10091 l L U)) (aux_sym_3073 l C) =
            RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 S) (aux_sym_3073 l C) ∧
          aux_sym_3429 (S + aux_sym_10091 l L U) *
                   RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 (S + aux_sym_10091 l L U)) (polyAlgHomDef (aux_sym_3073 l C)) =
            aux_sym_3429 S * RatFunc.eval (algebraMap aux_sym_1797 L) (aux_sym_10735 S) (polyAlgHomDef (aux_sym_3073 l C))

def polyAlgHomAevalDef_12 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) * polyAlgHomDef (aux_sym_3073 l C) ^ 2 = aeval (aux_sym_3073 l C) (g l C)

def polyAlgHomAevalDef_6 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) * polyAlgHomDef (aux_sym_1849 l C) ^ 2 =
        (aux_sym_61 l C : RatFunc aux_sym_1797) * aeval (aux_sym_1849 l C) (aux_sym_6347 l C)

def polyAlgHomDef_12 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] (l : aux_sym_1797) (ξ : RatFunc aux_sym_1797),
    polyDef_4 l ξ = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) * M l (ξ / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l))

def algHomDef_187 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc aux_sym_1797) (α β : aux_sym_1797),
      M l z = algebraMap aux_sym_1797 (RatFunc aux_sym_1797) α + algebraMap aux_sym_1797 (RatFunc aux_sym_1797) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def derivationMvpolyAevalDef_8 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (δ : Derivation ℤ aux_sym_1797 aux_sym_1797), δ l = 1 →
      ∀ i : Fin 5, δ (aux_sym_2737 l C i) = MvPolynomial.aeval (aux_sym_2737 l C) (D ℤ (MvPolynomial.X i))

def aux_sym_8336 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] [Finite C'],
      aux_sym_61 l C = aux_sym_61 l C' → aux_sym_2737 l C = aux_sym_2737 l C' → C = C'

def aux_sym_3077 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (aux_sym_2737 l C) (AuxNs261 ℤ) ≠ 0

def auxDef_2613 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C], aux_sym_8606 (aux_sym_2737 l C)

def numberFieldFinrankLogDef_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C],
      Height.logHeight (auxDef_13820 l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * aux_decl_372 l + 25 * Real.log (6 * (aux_sym_61 l C : ℝ))

def numberFieldLogDef_16 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C], aux_sym_390 l hl ∉ C →
      aux_decl_372 (aux_sym_9676 l C) ≤ 2 * aux_decl_372 l + 20 * Real.log (2 * (aux_sym_61 l C : ℝ))

end

end aux_sym_8266.V
