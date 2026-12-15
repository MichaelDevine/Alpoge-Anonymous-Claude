import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves240
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_1006 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e.symm : m → n) S ≫ AffineSpace.reindex (e : n → m) S =
      𝟙 (AffineSpace n S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

private theorem schemes_curves_eq_of_scheme_lem_246 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace.reindex (e : n → m) S ≫ AffineSpace.reindex (e.symm : m → n) S =
      𝟙 (AffineSpace m S) := by
  ext1
  · simp
  · rename_i i
    simp
    show (ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e : n → m) S)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (AffineSpace.reindex (e.symm : m → n) S)))
          (AffineSpace.coord S i)) = AffineSpace.coord S i
    simp

def schemesCurvesDef_128 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    AffineSpace n S ≅ AffineSpace m S where
  hom := AffineSpace.reindex (e.symm : m → n) S
  inv := AffineSpace.reindex (e : n → m) S
  hom_inv_id := schemes_curves_eq_of_scheme_lem_1006 e S
  inv_hom_id := schemes_curves_eq_of_scheme_lem_246 e S

@[simp]
theorem schemes_curves_eq_of_scheme_lem_1132 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemesCurvesDef_128 e S).hom = AffineSpace.reindex (e.symm : m → n) S := rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_610 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemesCurvesDef_128 e S).inv = AffineSpace.reindex (e : n → m) S := rfl

theorem schemes_curves_eq_of_scheme_lem_1156 {n m : Type u} (e : n ≃ m) (S : Scheme.{u}) :
    (schemesCurvesDef_128 e S).hom ≫ (AffineSpace m S ↘ S) = (AffineSpace n S ↘ S) := by
  simp [schemesCurvesDef_128, AffineSpace.reindex]

theorem schemes_curves_eq_of_scheme_lem_750 {n m : Type u} (e : n ≃ m) (S : Scheme.{u})
    {Z : Scheme.{u}} (g : S ⟶ Z) :
    (schemesCurvesDef_128 e S).hom ≫ (AffineSpace m S ↘ S) ≫ g = (AffineSpace n S ↘ S) ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_1156]

theorem schemes_curves_eq_lem_3318 (k : Type u) [Field k] {n m : Type u} (e : n ≃ m) :
    (schemesCurvesDef_128 e (Spec (CommRingCat.of k))).hom ≫ schemesCurvesDef_584 k m =
      schemesCurvesDef_584 k n := by
  exact schemes_curves_eq_of_scheme_lem_1156 e (Spec (CommRingCat.of k))

theorem schemes_curves_eq_of_scheme_lem_1048 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) {Z : Scheme.{u}} (g : Spec (CommRingCat.of k) ⟶ Z) :
    (schemesCurvesDef_128 e (Spec (CommRingCat.of k))).hom ≫ schemesCurvesDef_584 k m ≫ g =
      schemesCurvesDef_584 k n ≫ g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3318]

def schemeDef_212 (n : ℕ) : ULift.{u, 0} (Fin n ⊕ Fin 1) ≃ ULift.{u, 0} (Fin (n + 1)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

def schemeDef_54 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : SchemesCurvesNs736 k Y p) (n : ℕ)
    (φ : G.schemeDef_56 ≅ schemeDef_222 k (ULift.{u, 0} (Fin n))) :
    G.schemeDef_56 ⟶ schemeDef_222 k (ULift.{u, 0} (Fin (n + 1))) :=
  φ.hom ≫ schemesCurvesDef_814 k n 1 ≫
    (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k))).hom

theorem closed_prop_of_scheme_lem_12 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : SchemesCurvesNs736 k Y p) (n : ℕ)
    (φ : G.schemeDef_56 ≅ schemeDef_222 k (ULift.{u, 0} (Fin n))) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_54 G n φ) := by
  have h : AlgebraicGeometry.IsClosedImmersion
      (φ.hom ≫ schemesCurvesDef_814 k n 1 ≫
        (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  exact h

theorem schemes_curves_eq_of_scheme_lem_1106 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    {p : Y ⟶ Spec (CommRingCat.of k)} (G : SchemesCurvesNs736 k Y p) (n : ℕ)
    (φ : G.schemeDef_56 ≅ schemeDef_222 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) = G.idealSchemeDef_48) :
    schemeDef_54 G n φ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + 1))) =
      G.idealSchemeDef_48 := by
  have h : schemeDef_54 G n φ =
      φ.hom ≫ schemesCurvesDef_814 k n 1 ≫
        (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h]
  simp only [Category.assoc]
  rw [schemes_curves_eq_lem_3318, schemes_curves_eq_lem_706, hφ]

theorem schemes_curves_prop_of_scheme_lem_302 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) {k : Type u}
    [Field k] [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)}
    (G : SchemesCurvesNs736 k Y p) (n : ℕ)
    (φ : G.schemeDef_56 ≅ schemeDef_222 k (ULift.{u, 0} (Fin n))) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + 1))))
      (schemeDef_54 G n φ) 1 := by
  have h1 : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin 1)))
      (schemesCurvesDef_814 k n 1) 1 := schemes_curves_prop_lem_544 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n 1
  have h2 : SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + 1))))
      (schemesCurvesDef_814 k n 1 ≫
        (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k))).hom) 1 :=
    h1.schemes_curves_prop_of_closed_scheme_lem_64 (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + 1))))
      (schemes_curves_eq_lem_3318 k (schemeDef_212.{u} n))
  have h_step_hyp_50860 : schemeDef_54 G n φ =
      φ.hom ≫ schemesCurvesDef_814 k n 1 ≫
        (schemesCurvesDef_128 (schemeDef_212.{u} n) (Spec (CommRingCat.of k))).hom := rfl
  rw [h_step_hyp_50860]
  exact h2.schemes_curves_prop_of_scheme_lem_2 φ

def schemeDef_272 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (G : SchemesCurvesNs736 k Y p) (n : ℕ)
    (φ : G.schemeDef_56 ≅ schemeDef_222 k (ULift.{u, 0} (Fin n)))
    (hφ : φ.hom ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) = G.idealSchemeDef_48) :
    SchemesCurvesNs562 G where
  val_fld_4398 := 1
  dim := n + 1
  toAffine := schemeDef_54 G n φ
  prop_fld_708 := le_rfl
  finrank_le_lem_336 := Nat.succ_le_succ (Nat.zero_le n)
  closed_fld_6 := closed_prop_of_scheme_lem_12 G n φ
  val_fld_4614 := schemes_curves_eq_of_scheme_lem_1106 G n φ hφ
  val_fld_1810 := schemes_curves_prop_of_scheme_lem_302 polynomial_rings_eq_of_mvpoly_poly_lem_560 G n φ

def schemeDef_250 (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] :
    SchemesCurvesNs562 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) :=
  schemeDef_272 polynomial_rings_eq_of_mvpoly_poly_lem_560 (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) ((h_eq_hyp_2418 k Y polynomial_rings_eq_lem_6492).choose)
    (Iso.refl _) (by exact Category.id_comp _)

end SchemesCurvesNs936

end
