import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def ClosedSchemeStruct14 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p],
    ∃ (n : ℕ) (e : Y ⟶ schemeDef_222 k (ULift.{u} (Fin n))),
      AlgebraicGeometry.IsClosedImmersion e ∧ SchemesCurvesNs420 e.ker ∧
        e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n)) = p

def IdealStruct58 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u} (Fin n)))
      ([] : List (schemeDef_222 k (ULift.{u} (Fin n))).IdealSheafData)

def SchemesCurvesStruct202 : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u} (Fin n)))

def ClosedSchemeStruct4 : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p] (n m : ℕ)
    (e₁ : Y ⟶ schemeDef_222 k (ULift.{u} (Fin n)))
    [AlgebraicGeometry.IsClosedImmersion e₁]
    (e₂ : Y ⟶ schemeDef_222 k (ULift.{u} (Fin m)))
    [AlgebraicGeometry.IsClosedImmersion e₂],
    e₁ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n)) = p →
    e₂ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin m)) = p →
    ∃ Φ : schemeDef_222 k (ULift.{u} (Fin n ⊕ Fin m)) ≅
            schemeDef_222 k (ULift.{u} (Fin n ⊕ Fin m)),
      Φ.hom ≫ schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) =
          schemesCurvesDef_584 k (ULift.{u} (Fin n ⊕ Fin m)) ∧
        AffineSpace.homOfVector p (schemeDef_86 n m e₁) ≫ Φ.hom =
          AffineSpace.homOfVector p (schemeDef_6 n m e₂)

abbrev SchemesCurvesNs402 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y], SchemesCurvesNs174 Y

def SchemeStruct90 (R : SchemesCurvesNs402.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    [AlgebraicGeometry.IsReduced V] [AlgebraicGeometry.IsAffine V]
    (φ : V ⟶ Y) [AlgebraicGeometry.IsOpenImmersion φ],
    φ ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934 → SchemesCurvesNs566 φ (R k V polynomial_rings_eq_lem_934) (R k Y polynomial_rings_eq_lem_6492)

def SchemeStruct36 (R : SchemesCurvesNs402.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y W : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (matrix_linear_eq_lem_7568 : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType matrix_linear_eq_lem_7568] [AlgebraicGeometry.QuasiCompact matrix_linear_eq_lem_7568]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ polynomial_rings_eq_lem_6492 = matrix_linear_eq_lem_7568 → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) →
    SchemesCurvesNs138 φ (R k W matrix_linear_eq_lem_7568) (R k Y polynomial_rings_eq_lem_6492)

def SchemeStruct76 (R : SchemesCurvesNs402.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (injDef p K)]
    [AlgebraicGeometry.IsAffine (injDef p K)],
    SchemesCurvesNs138 (schemeDef_130 p K)
      (R K (injDef p K) (schemeDef_236 p K)) (R k Y p)

def IsSchemePropPred2 (R : SchemesCurvesNs402.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (B : SchemesCurvesNs174 Y) : Prop :=
  ∀ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    [AlgebraicGeometry.IsReduced W] [AlgebraicGeometry.IsAffine W]
    (φ : W ⟶ Y) [AlgebraicGeometry.Etale φ],
    φ ≫ p = q → (∀ y : ↥Y, ∃ w : ↥W, φ.base w = y) → SchemesCurvesNs138 φ (R k W q) B

def IsSchemeExistsPred14 (R : SchemesCurvesNs402.{u}) : Prop :=
  SchemeStruct36 R →
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
    ∃ B : SchemesCurvesNs174 Y, (∀ i, i < B.length → B.center i ≠ ⊤) ∧ IsSchemePropPred2 R k Y p B

def IsSchemeEqPred2 (R : SchemesCurvesNs402.{u}) : Prop :=
  SchemeStruct90 R → SchemeStruct76 R →
  ∀ F : SchemeStruct64.{u},
    (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
      [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
      IsSchemePropPred2 R k X f (F k X f)) →
    SchemeStruct74 F

end SchemesCurvesNs936
