import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesDvdPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme258
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)

def schemesCurvesDef_80 (i : ℕ) : S.artinGaloisDef_40 i ⟶ Spec (CommRingCat.of k) :=
  S.schemesCurvesDef_470.schemesCurvesDef_52 i ≫ S.idealSchemeDef_48

@[simp] theorem schemes_curves_eq_lem_660 (i : ℕ) :
    S.schemesCurvesDef_80 i = S.schemesCurvesDef_470.schemesCurvesDef_52 i ≫ S.idealSchemeDef_48 := rfl

def boundary_2 (i : ℕ) : List (S.artinGaloisDef_40 i).IdealSheafData := S.idealSchemeDef_8.boundary i

theorem schemes_curves_eq_lem_2884 (i : ℕ) : S.boundary_2 i = S.idealSchemeDef_8.boundary i := rfl

def schemesCurvesDef_328 (i : ℕ) : S.schemeDef_268 i ⟶ S.schemeDef_268 0 :=
  Nat.rec (motive := fun j => S.schemeDef_268 j ⟶ S.schemeDef_268 0) (𝟙 _)
    (fun j ih => S.schemesCurvesDef_570 j ≫ ih) i

@[simp] theorem schemes_curves_eq_lem_2242 : S.schemesCurvesDef_328 0 = 𝟙 (S.schemeDef_268 0) := rfl

@[simp] theorem schemes_curves_eq_lem_112 (i : ℕ) :
    S.schemesCurvesDef_328 (i + 1) = S.schemesCurvesDef_570 i ≫ S.schemesCurvesDef_328 i := rfl

def schemesCurvesDef_364 : S.schemeDef_268 0 ⟶ Y :=
  (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom

theorem schemes_curves_eq_lem_3136 :
    S.schemesCurvesDef_364 = (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom := rfl

theorem schemes_curves_eq_lem_476 : S.schemesCurvesDef_364 ≫ polynomial_rings_eq_lem_6492 = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0 := by
  have h_eq_hyp_2418 : S.emb ≫ S.idealSchemeDef_48 = polynomial_rings_eq_lem_6492 := S.val_fld_658
  have hz : S.schemesCurvesDef_470.schemesCurvesDef_52 0 = S.schemesCurvesDef_470.isoZero.hom :=
    SchemesCurvesNs174.schemes_curves_eq_lem_120 S.schemesCurvesDef_470
  have hspec := S.schemes_curves_eq_lem_3482
  calc S.schemesCurvesDef_364 ≫ polynomial_rings_eq_lem_6492
      = (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom ≫ polynomial_rings_eq_lem_6492 := by
        rw [schemes_curves_eq_lem_3136, Category.assoc]
    _ = ((coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom ≫
          (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)) ≫
          (S.schemesCurvesDef_470.isoZero.hom ≫ S.idealSchemeDef_48) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, h_eq_hyp_2418]
    _ = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0 := by
        rw [hspec, schemes_curves_eq_lem_660, hz]

def schemesCurvesDef_448 (i : ℕ) : S.schemeDef_120 i ⟶ Y :=
  S.schemesCurvesDef_642 i ≫ S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364

theorem schemes_curves_eq_lem_3936 (i : ℕ) :
    S.schemesCurvesDef_448 i = S.schemesCurvesDef_642 i ≫ S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364 := rfl

def IsSchemesCurvesEqPred72 : Prop := S.idealDef_222 S.mvpolyPolySuppDef = ⊤

def IsSchemesCurvesLtPred2 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef →
    AlgebraicGeometry.Smooth (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i)

def IsSchemesCurvesLtPred4 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef →
    Dense ((S.schemesCurvesDef_448 i).base ⁻¹' (polynomial_rings_eq_lem_6492.smoothLocus : Set ↥Y))

def IsSchemesCurvesEqPred244 (h : S.IsSchemesCurvesLtPred8) : Prop :=
  (S.schemesCurvesDef_326 h).IsSuppSchemeLtPred4 ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def IsClosedSchemeExistsPred4 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef →
    ∃ (T : (S.idealDef_184 i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.idealDef_184 i).subscheme))) ∧
      ∃ e : S.schemeDef_120 i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.idealDef_184 i).subschemeι = S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i

def IsSuppLtPred4 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef → ∀ (j : ℕ) (hj : j < (S.boundary_2 i).length),
    ∀ C ∈ irreducibleComponents ↥(S.schemeDef_120 i),
      ¬ ((S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base '' C ⊆
        ((((S.boundary_2 i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
          Set ↥(S.artinGaloisDef_40 i)))

def IsSuppLtPred : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef →
    (S.schemesCurvesDef_448 i).base ⁻¹' ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base ⁻¹'
        (⋃ D ∈ S.boundary_2 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i)))

def IsSchemesCurvesLtPred14 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef → SchemesCurvesBaseNs2 (S.schemesCurvesDef_80 i) (S.idealDef_184 i) (S.boundary_2 i)

def IsSchemesCurvesLePred6 : Prop :=
  ∀ i, i ≤ S.mvpolyPolySuppDef → AlgebraicGeometry.Smooth (S.schemesCurvesDef_80 i)

def IsSchemesCurvesLePred50 : Prop :=
  ∀ i, i ≤ S.mvpolyPolySuppDef → SchemesCurvesNs108 (S.schemesCurvesDef_80 i) (S.boundary_2 i)

theorem schemes_curves_eq_lem_3212 (h : S.IsSchemesCurvesLtPred8) (j : ℕ) :
    (coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j =
      S.schemesCurvesDef_328 j ≫ S.schemesCurvesDef_364 := by
  induction j with
  | zero =>
    have h0 : (S.schemesCurvesDef_326 h).schemesCurvesDef_52 0 = S.schemesCurvesDef_610.hom :=
      SchemesCurvesNs174.schemes_curves_eq_lem_120 (S.schemesCurvesDef_326 h)
    rw [h0, S.schemes_curves_eq_lem_2242, Category.id_comp, S.schemes_curves_eq_lem_3136]
  | succ j ih =>
    have h_step_hyp_8128 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ j) = S.schemesCurvesDef_22 j := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892]
      exact S.schemes_curves_eq_lem_1852 j
    have hd := (S.schemesCurvesDef_326 h).schemes_curves_eq_lem_1100 (Nat.le_succ j)
    rw [h_step_hyp_8128] at hd
    have e1 : (coprod.inl : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 (j + 1)) ≫
          (S.schemesCurvesDef_326 h).schemesCurvesDef_52 (j + 1)
        = ((coprod.inl : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 (j + 1)) ≫ S.schemesCurvesDef_22 j)
            ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j :=
      ((Category.assoc (coprod.inl : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 (j + 1))
            (S.schemesCurvesDef_22 j) ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 j)).trans
        (congrArg (fun f : S.schemeDef_206 (j + 1) ⟶ Y =>
          (coprod.inl : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 (j + 1)) ≫ S.schemesCurvesDef_22 j)
            ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j
        = (S.schemesCurvesDef_570 j ≫ (coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j))
            ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j :=
      congrArg (fun g : S.schemeDef_268 (j + 1) ⟶ S.schemeDef_206 j =>
        g ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j) (S.schemes_curves_eq_lem_1814 j)
    have matrix_linear_eq_lem_9940 : (S.schemesCurvesDef_570 j ≫ (coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j))
                 ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j
        = S.schemesCurvesDef_570 j ≫ ((coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j)
            ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j) :=
      Category.assoc _ _ _
    have matrix_linear_eq_lem_662 : S.schemesCurvesDef_570 j ≫ ((coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j)
                 ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j)
        = S.schemesCurvesDef_570 j ≫ (S.schemesCurvesDef_328 j ≫ S.schemesCurvesDef_364) :=
      congrArg (fun g : S.schemeDef_268 j ⟶ Y => S.schemesCurvesDef_570 j ≫ g) ih
    have matrix_linear_eq_lem_8308 : S.schemesCurvesDef_570 j ≫ (S.schemesCurvesDef_328 j ≫ S.schemesCurvesDef_364)
        = S.schemesCurvesDef_328 (j + 1) ≫ S.schemesCurvesDef_364 := by
      rw [S.schemes_curves_eq_lem_112 j, Category.assoc]
    exact e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans (matrix_linear_eq_lem_662.trans matrix_linear_eq_lem_8308)))

end SchemesCurvesNs374

def IsSchemesCurvesPropPred52 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesEqPred72

def IsSchemesCurvesPropPred46 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLtPred2

def IsSchemesCurvesPropPred66 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLtPred4

def IsSchemesCurvesPropPred14 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (h_step_hyp_42410 : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesEqPred244 (h_step_hyp_42410 k Y polynomial_rings_eq_lem_6492)

def IsSchemesCurvesPropPred36 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsClosedSchemeExistsPred4

def IsSchemesCurvesPropPred4 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppLtPred4

def IsSchemesCurvesPropPred34 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppLtPred

def IsSchemesCurvesPropPred100 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLtPred14

def IsSchemesCurvesPropPred42 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred6

def IsSchemesCurvesPropPred90 (A : IdealSchemeStruct58.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct14.{u})
    (h_step_hyp_59650 : IdealStruct58.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred50

private theorem schemes_curves_prop_of_scheme_lem_544 {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem schemes_curves_eq_of_scheme_lem_538 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem schemes_curves_prop_lem_370 {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem schemes_curves_prop_of_ideal_scheme_lem_340 {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : SchemesCurvesNs636 D := fun x => (hX.false x).elim

private theorem schemes_curves_prop_of_scheme_lem_614 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_718 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_316 {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : SchemesCurvesNs636 (idealSchemeDef_26 g W)) :
    SchemesCurvesNs636 (idealSchemeDef_26 f W) := by
  rw [h]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_520 {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU coeff_ne_zero_of_val_lem
  obtain ⟨z, hz⟩ := coeff_ne_zero_of_val_lem
  by_cases h_log_height_finrank_le_hyp : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := h_log_height_finrank_le_hyp
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, h_step_hyp_16180⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, h_step_hyp_16180⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [schemes_curves_eq_of_scheme_lem_150]
      exact h_log_height_finrank_le_hyp
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, h_step_hyp_16180⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, h_step_hyp_16180⟩

private theorem schemes_curves_prop_of_scheme_lem_230 {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine schemes_curves_prop_of_scheme_lem_520 _ ?_ ?_
  · rwa [schemes_curves_eq_of_scheme_lem_538] at hA
  · rwa [schemes_curves_eq_of_scheme_lem_538] at hB

private theorem schemes_curves_prop_of_scheme_lem_586 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine schemes_curves_prop_of_scheme_lem_230 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem schemes_curves_prop_of_scheme_lem_764 {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : SchemesCurvesNs636 (idealSchemeDef_26 a W)) (hb : SchemesCurvesNs636 (idealSchemeDef_26 b W)) :
    SchemesCurvesNs636 (idealSchemeDef_26 (coprod.desc a b) W) := by
  refine SchemesCurvesNs636.schemes_curves_prop_of_scheme_lem_424 (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem schemes_curves_prop_of_scheme_lem_70 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact closed_scheme_eq_lem_2 _
  exact schemes_curves_prop_of_scheme_lem_614 hdesc.symm (schemes_curves_prop_of_scheme_lem_288 _ _ hA' hP)

private theorem schemes_curves_prop_of_scheme_lem_112 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact schemes_curves_prop_of_scheme_lem_230 g W (schemes_curves_prop_lem_370 _) hP

private theorem schemes_curves_prop_of_scheme_lem_482 {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : SchemesCurvesNs636 (idealSchemeDef_26 ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    SchemesCurvesNs636 (idealSchemeDef_26 g W) :=
  SchemesCurvesNs636.schemes_curves_prop_of_scheme_lem_424 g W (schemes_curves_prop_of_ideal_scheme_lem_340 hA _) hP

private theorem schemes_curves_prop_of_scheme_lem_286 {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_800 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_588 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_412 {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : SchemesCurvesNs636 (idealSchemeDef_26 g W)) :
    SchemesCurvesNs636 (idealSchemeDef_26 (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem schemes_curves_mem_of_cont_lem {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have h_subset_hyp_152 : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have h_log_hyp_54 := hmax hb' h_subset_hyp_152
  intro x hx
  exact ⟨f x, h_log_hyp_54 ⟨x, hx, rfl⟩, hgf x⟩

private theorem supp_mem_of_ideal_scheme_lem_12 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [ideal_eq_of_scheme_lem_114]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [schemes_curves_eq_of_ideal_scheme_lem_100]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem supp_eq_of_ideal_scheme_lem_28 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem schemes_curves_le_of_scheme_lem_86 (h_eq_hyp_2370 : IsIdealSchemeEqPred.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : SchemesCurvesNs174 X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.schemesCurvesDef_52 i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120 s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.IsAbsEqPred4 n) :=
        schemes_curves_prop_of_scheme_lem_856 s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.schemesCurvesDef_52 n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.schemesCurvesDef_78 n) :=
        h_eq_hyp_2370 _ _ _ _ (s.schemes_curves_prop_lem_1402 n hlt)
      have h1 : s.schemesCurvesDef_78 n ≫ s.schemesCurvesDef_52 n = s.schemesCurvesDef_52 (n + 1) := by
        rw [SchemesCurvesNs174.schemes_curves_eq_lem_2434]
        exact s.schemes_curves_eq_lem_1100 (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem schemes_curves_eq_of_scheme_lem_1024 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    ∀ i : ℕ, S.schemesCurvesDef_328 i ≫ S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0 = S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i := by
  intro i
  induction i with
  | zero => rw [S.schemes_curves_eq_lem_2242, Category.id_comp]
  | succ j ih =>
      have h2 : S.idealDef_10 j ≫ S.schemesCurvesDef_470.schemesCurvesDef_52 j = S.schemesCurvesDef_470.schemesCurvesDef_52 (j + 1) := by
        rw [show S.idealDef_10 j = S.schemesCurvesDef_470.schemesCurvesDef_78 j from rfl, SchemesCurvesNs174.schemes_curves_eq_lem_2434]
        exact S.schemesCurvesDef_470.schemes_curves_eq_lem_1100 (Nat.le_succ j)
      have h1 : S.idealDef_10 j ≫ S.schemesCurvesDef_80 j = S.schemesCurvesDef_80 (j + 1) := by
        rw [S.schemes_curves_eq_lem_660 j, S.schemes_curves_eq_lem_660 (j + 1), ← Category.assoc, h2]
      calc S.schemesCurvesDef_328 (j + 1) ≫ S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0
          = S.schemesCurvesDef_570 j ≫ (S.schemesCurvesDef_328 j ≫ S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0) := by
            rw [S.schemes_curves_eq_lem_112 j, Category.assoc]
        _ = S.schemesCurvesDef_570 j ≫ S.IsSchemesCurvesLePred14 j ≫ S.schemesCurvesDef_80 j := by rw [ih]
        _ = (S.schemesCurvesDef_570 j ≫ S.IsSchemesCurvesLePred14 j) ≫ S.schemesCurvesDef_80 j := by rw [Category.assoc]
        _ = (S.IsSchemesCurvesLePred14 (j + 1) ≫ S.idealDef_10 j) ≫ S.schemesCurvesDef_80 j := by rw [S.schemes_curves_eq_lem_3074]
        _ = S.IsSchemesCurvesLePred14 (j + 1) ≫ (S.idealDef_10 j ≫ S.schemesCurvesDef_80 j) := by rw [Category.assoc]
        _ = S.IsSchemesCurvesLePred14 (j + 1) ≫ S.schemesCurvesDef_80 (j + 1) := by rw [h1]

private theorem schemes_curves_eq_of_scheme_lem_650 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (i : ℕ) :
    S.schemesCurvesDef_448 i ≫ polynomial_rings_eq_lem_6492 = S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i := by
  rw [S.schemes_curves_eq_lem_3936 i, Category.assoc, Category.assoc, S.schemes_curves_eq_lem_476,
    schemes_curves_eq_of_scheme_lem_1024 S i]

private theorem schemes_curves_eq_of_scheme_lem_100 {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (core_arithmetic_eq_lem_15176 : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← core_arithmetic_eq_lem_15176, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem schemes_curves_prop_of_scheme_lem_874 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (h_step_hyp_46464 : S.IsClosedSchemeExistsPred4) (h_step_hyp_43238 : S.IsSuppLtPred4)
    (h_step_hyp_46270 : S.IsSuppLtPred) (h_step_hyp_452 : S.IsSchemesCurvesLtPred14) (h_step_hyp_62310 : S.IsSchemesCurvesLePred50)
    (h_step_hyp_38642 : S.IsSchemesCurvesLePred6) (h_step_hyp_22350 : IdealClosedSuppStruct.{u})
    (i : ℕ) (hi : i < S.mvpolyPolySuppDef) :
    SchemesCurvesNs636 (idealSchemeDef_26 (S.schemesCurvesDef_448 i) (schemeDef_152 polynomial_rings_eq_lem_6492)) := by
  obtain ⟨T, h_step_hyp_30240, e, he⟩ := h_step_hyp_46464 i hi
  have : AlgebraicGeometry.Smooth (S.schemesCurvesDef_80 i) := h_step_hyp_38642 i (le_of_lt hi)
  have h_step_hyp_40996 : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.schemeDef_120 i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have h_eq_hyp_5218 : e.inv ≫ (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i) = T.ι ≫ (S.idealDef_184 i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base (e.inv.base x)
        = (T.ι ≫ (S.idealDef_184 i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.artinGaloisDef_40 i => f.base x) h_eq_hyp_5218
    simpa using hh
  have h_diff_on_diff_eventually_hyp : ∀ D ∈ S.boundary_2 i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.idealDef_184 i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.schemeDef_120 i) :=
      schemes_curves_mem_of_cont_lem e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have h_step_hyp_6472 : (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.idealDef_184 i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := h_step_hyp_43238 i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [h_step_hyp_6472]; exact hsub)
  have h_step_hyp_20950 := h_step_hyp_22350 k (S.artinGaloisDef_40 i) (S.schemesCurvesDef_80 i) (S.boundary_2 i) (S.idealDef_184 i)
      (h_step_hyp_62310 i (le_of_lt hi)) (h_step_hyp_452 i hi) T h_step_hyp_30240 h_diff_on_diff_eventually_hyp
  have hpre : ∀ W : Set ↥(S.artinGaloisDef_40 i),
      (T.ι ≫ (S.idealDef_184 i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have h_step_hyp_18746 : (((((S.boundary_2 i).prod.comap
        (T.ι ≫ (S.idealDef_184 i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.idealDef_184 i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundary_2 i,
          ((D.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i))) := by
    rw [supp_eq_of_ideal_scheme_lem_28, supp_mem_of_ideal_scheme_lem_12]
  have hrp : idealSchemeDef_26 (e.inv ≫ S.schemesCurvesDef_448 i) (schemeDef_152 polynomial_rings_eq_lem_6492)
      = ((S.boundary_2 i).prod.comap (T.ι ≫ (S.idealDef_184 i).subschemeι)).radical := by
    refine schemes_curves_eq_of_ideal_supp_lem_46 _ _ _ ?_
    rw [h_step_hyp_18746, hpre, ← h_step_hyp_46270 i hi, schemes_curves_eq_of_scheme_lem_538]
  refine SchemesCurvesNs636.schemes_curves_prop_of_ideal_scheme_lem_66 (idealSchemeDef_26 (S.schemesCurvesDef_448 i) (schemeDef_152 polynomial_rings_eq_lem_6492))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => h_step_hyp_40996) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [schemes_curves_eq_of_scheme_lem_820 e.inv (S.schemesCurvesDef_448 i) (schemeDef_152 polynomial_rings_eq_lem_6492), hrp]
    exact h_step_hyp_20950

private theorem schemes_curves_le_of_scheme_lem_72 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (G : ∀ j, S.schemeDef_40 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.schemesCurvesDef_448 j))
    (h_step_hyp_40010 : S.IsSchemesCurvesLtPred2) :
    ∀ j, j ≤ S.mvpolyPolySuppDef → AlgebraicGeometry.Smooth (G j ≫ polynomial_rings_eq_lem_6492) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact schemes_curves_prop_of_scheme_lem_544 (G 0 ≫ polynomial_rings_eq_lem_6492)
  | succ j ih =>
      intro hj
      have hj' : j < S.mvpolyPolySuppDef := hj
      have e1 : G (j + 1) ≫ polynomial_rings_eq_lem_6492
          = coprod.desc (G j ≫ polynomial_rings_eq_lem_6492) (S.schemesCurvesDef_448 j ≫ polynomial_rings_eq_lem_6492) :=
        (congrArg (fun t : S.schemeDef_40 (j + 1) ⟶ Y => t ≫ polynomial_rings_eq_lem_6492) (hG j)).trans
          (coprod.desc_comp polynomial_rings_eq_lem_6492 (G j) (S.schemesCurvesDef_448 j))
      refine schemes_curves_prop_of_scheme_lem_614 e1 ?_
      refine schemes_curves_prop_of_scheme_lem_288 _ _ (ih (le_of_lt hj')) ?_
      exact schemes_curves_prop_of_scheme_lem_614 (schemes_curves_eq_of_scheme_lem_650 S j) (h_step_hyp_40010 j hj')

private theorem schemes_curves_le_of_scheme_lem_124 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (G : ∀ j, S.schemeDef_40 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.schemesCurvesDef_448 j))
    (h_step_hyp_10650 : S.IsSchemesCurvesLtPred4) :
    ∀ j, j ≤ S.mvpolyPolySuppDef → Dense ((G j).base ⁻¹' (polynomial_rings_eq_lem_6492.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.schemeDef_40 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact schemes_curves_prop_lem_370 _
  | succ j ih =>
      intro hj
      have hj' : j < S.mvpolyPolySuppDef := hj
      refine schemes_curves_prop_of_scheme_lem_718 (hG j) _ ?_
      exact schemes_curves_prop_of_scheme_lem_586 _ _ _ (ih (le_of_lt hj')) (h_step_hyp_10650 j hj')

private theorem schemes_curves_prop_of_scheme_lem_710 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (G : ∀ j, S.schemeDef_40 j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.schemesCurvesDef_448 j))
    (h_step_hyp_46464 : S.IsClosedSchemeExistsPred4) (h_step_hyp_43238 : S.IsSuppLtPred4)
    (h_step_hyp_46270 : S.IsSuppLtPred) (h_step_hyp_452 : S.IsSchemesCurvesLtPred14) (h_step_hyp_62310 : S.IsSchemesCurvesLePred50)
    (h_step_hyp_38642 : S.IsSchemesCurvesLePred6) (h_step_hyp_22350 : IdealClosedSuppStruct.{u}) :
    ∀ j, j ≤ S.mvpolyPolySuppDef → SchemesCurvesNs636 (idealSchemeDef_26 (G j) (schemeDef_152 polynomial_rings_eq_lem_6492)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact schemes_curves_prop_of_ideal_scheme_lem_340 (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (idealSchemeDef_26 (G 0) (schemeDef_152 polynomial_rings_eq_lem_6492))
  | succ j ih =>
      intro hj
      have hj' : j < S.mvpolyPolySuppDef := hj
      refine schemes_curves_prop_of_scheme_lem_316 (hG j) _ ?_
      exact schemes_curves_prop_of_scheme_lem_764 _ _ _ (ih (le_of_lt hj'))
        (schemes_curves_prop_of_scheme_lem_874 S h_step_hyp_46464 h_step_hyp_43238 h_step_hyp_46270 h_step_hyp_452 h_step_hyp_62310 h_step_hyp_38642
          h_step_hyp_22350 j hj')

private theorem schemes_curves_prop_of_scheme_lem_400 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (h : S.IsSchemesCurvesLtPred8)
    (h_step_hyp_12918 : S.IsSchemesCurvesEqPred72) (h_step_hyp_40010 : S.IsSchemesCurvesLtPred2) (h_step_hyp_10650 : S.IsSchemesCurvesLtPred4)
    (h_step_hyp_6672 : S.IsSchemesCurvesEqPred244 h) (h_step_hyp_46464 : S.IsClosedSchemeExistsPred4)
    (h_step_hyp_43238 : S.IsSuppLtPred4) (h_step_hyp_46270 : S.IsSuppLtPred)
    (h_step_hyp_452 : S.IsSchemesCurvesLtPred14) (h_step_hyp_38642 : S.IsSchemesCurvesLePred6) (h_step_hyp_62310 : S.IsSchemesCurvesLePred50)
    (h_step_hyp_22350 : IdealClosedSuppStruct.{u}) (h_eq_hyp_2370 : IsIdealSchemeEqPred.{u}) :
    SchemesCurvesNs48 k Y polynomial_rings_eq_lem_6492 (S.schemesCurvesDef_126 h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := schemes_curves_prop_of_scheme_lem_724 polynomial_rings_eq_lem_6492
  have h_norm_lt_hyp_86 : ∀ j : ℕ, S.schemesCurvesDef_22 j ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j
      = (S.schemesCurvesDef_326 h).schemesCurvesDef_52 (j + 1) := by
    intro j
    have h_step_hyp_8128 : (S.schemesCurvesDef_326 h).ideal_prime_eq_zero_lem (Nat.le_succ j) = S.schemesCurvesDef_22 j := by
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_2892]
      exact S.schemes_curves_eq_lem_1852 j
    have hd := (S.schemesCurvesDef_326 h).schemes_curves_eq_lem_1100 (Nat.le_succ j)
    rw [h_step_hyp_8128] at hd
    exact hd
  have h_step_hyp_38784 : ∀ j : ℕ, S.schemesCurvesDef_642 j ≫ ((coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j) ≫
      (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j) = S.schemesCurvesDef_448 j := by
    intro j
    rw [S.schemes_curves_eq_lem_3212 h j]
    exact (S.schemes_curves_eq_lem_3936 j).symm
  have h_deriv_eq_hyp_16 : ∀ j : ℕ,
      ((coprod.inr : S.schemeDef_40 (j + 1) ⟶ S.schemeDef_206 (j + 1)) ≫
          (S.schemesCurvesDef_326 h).schemesCurvesDef_52 (j + 1))
        = coprod.desc ((coprod.inr : S.schemeDef_40 j ⟶ S.schemeDef_206 j) ≫
            (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j) (S.schemesCurvesDef_448 j) := fun j =>
    schemes_curves_eq_of_scheme_lem_100 (S.schemesCurvesDef_642 j) (S.schemesCurvesDef_22 j) ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 (j + 1))
      ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 j) (S.schemesCurvesDef_448 j) (coprod.inr_desc _ _) (h_norm_lt_hyp_86 j) (h_step_hyp_38784 j)
  have h_step_hyp_29644 : IsEmpty ↥(S.schemeDef_268 S.mvpolyPolySuppDef) := by
    have h2 : Set.range ⇑(S.IsSchemesCurvesLePred14 S.mvpolyPolySuppDef)
        = (((S.idealDef_222 S.mvpolyPolySuppDef).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 S.mvpolyPolySuppDef)) :
          Set ↥(S.artinGaloisDef_40 S.mvpolyPolySuppDef)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.idealDef_222 S.mvpolyPolySuppDef).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 S.mvpolyPolySuppDef)) :
        Set ↥(S.artinGaloisDef_40 S.mvpolyPolySuppDef)) = ∅ := by
      have h1 : S.idealDef_222 S.mvpolyPolySuppDef = ⊤ := h_step_hyp_12918
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.schemesCurvesDef_126 h).schemesCurvesDef_12
      = eqToHom (SchemesCurvesNs174.schemes_curves_eq_lem_2524 (S.schemesCurvesDef_326 h)) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_12 :=
    SchemesCurvesNs174.schemes_curves_eq_lem_1222 (S.schemesCurvesDef_326 h)
  have h_eq_hyp_8274 : (S.schemesCurvesDef_326 h).schemesCurvesDef_12 = (S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef :=
    SchemesCurvesNs174.scheme_le_lem_6 (S.schemesCurvesDef_326 h)
  have h_step_hyp_26076 : AlgebraicGeometry.Smooth
      (((coprod.inr : S.schemeDef_40 S.mvpolyPolySuppDef ⟶ S.schemeDef_206 S.mvpolyPolySuppDef) ≫
        (S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef) ≫ polynomial_rings_eq_lem_6492) :=
    schemes_curves_le_of_scheme_lem_72 S
      (fun j => (coprod.inr : S.schemeDef_40 j ⟶ S.schemeDef_206 j) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j)
      h_deriv_eq_hyp_16 h_step_hyp_40010 S.mvpolyPolySuppDef le_rfl
  have h_step_hyp_17130 : Dense ((((coprod.inr : S.schemeDef_40 S.mvpolyPolySuppDef ⟶ S.schemeDef_206 S.mvpolyPolySuppDef) ≫
      (S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef)).base ⁻¹' (polynomial_rings_eq_lem_6492.smoothLocus : Set ↥Y)) :=
    schemes_curves_le_of_scheme_lem_124 S
      (fun j => (coprod.inr : S.schemeDef_40 j ⟶ S.schemeDef_206 j) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j)
      h_deriv_eq_hyp_16 h_step_hyp_10650 S.mvpolyPolySuppDef le_rfl
  have h_step_hyp_34924 : SchemesCurvesNs636 (idealSchemeDef_26
      ((coprod.inr : S.schemeDef_40 S.mvpolyPolySuppDef ⟶ S.schemeDef_206 S.mvpolyPolySuppDef) ≫
        (S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef) (schemeDef_152 polynomial_rings_eq_lem_6492)) :=
    schemes_curves_prop_of_scheme_lem_710 S
      (fun j => (coprod.inr : S.schemeDef_40 j ⟶ S.schemeDef_206 j) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j)
      h_deriv_eq_hyp_16 h_step_hyp_46464 h_step_hyp_43238 h_step_hyp_46270 h_step_hyp_452 h_step_hyp_62310 h_step_hyp_38642 h_step_hyp_22350 S.mvpolyPolySuppDef le_rfl
  have h_step_hyp_11072 : AlgebraicGeometry.Smooth ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef ≫ polynomial_rings_eq_lem_6492) := by
    refine schemes_curves_prop_of_scheme_lem_70 (A := S.schemeDef_268 S.mvpolyPolySuppDef) (P := S.schemeDef_40 S.mvpolyPolySuppDef)
      ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 S.mvpolyPolySuppDef ≫ polynomial_rings_eq_lem_6492) h_step_hyp_29644 ?_
    exact schemes_curves_prop_of_scheme_lem_614 (Category.assoc _ _ _).symm h_step_hyp_26076
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, h_eq_hyp_8274]
    refine schemes_curves_prop_of_scheme_lem_286 _ _ _ ?_
    exact h_step_hyp_11072
  · rw [htop, h_eq_hyp_8274]
    exact schemes_curves_prop_of_scheme_lem_800 _ _
      (schemes_curves_le_of_scheme_lem_86 h_eq_hyp_2370 (S.schemesCurvesDef_326 h) S.mvpolyPolySuppDef le_rfl)
  · exact schemes_curves_dvd_of_scheme_lem_8 polynomial_rings_eq_lem_6492 _ (SchemesCurvesNs174.schemes_curves_prop_lem_1588 _ h_step_hyp_6672)
  · rw [htop, h_eq_hyp_8274]
    refine schemes_curves_prop_of_scheme_lem_588 _ _ _ ?_
    exact schemes_curves_prop_of_scheme_lem_112 (A := S.schemeDef_268 S.mvpolyPolySuppDef) (P := S.schemeDef_40 S.mvpolyPolySuppDef)
      _ _ h_step_hyp_29644 h_step_hyp_17130
  · exact SchemesCurvesNs174.schemes_curves_prop_lem_1588 _ h_step_hyp_6672
  · rw [htop, h_eq_hyp_8274]
    refine schemes_curves_prop_of_scheme_lem_412 _ _ _ ?_
    exact schemes_curves_prop_of_scheme_lem_482 (A := S.schemeDef_268 S.mvpolyPolySuppDef)
      (P := S.schemeDef_40 S.mvpolyPolySuppDef) _ _ h_step_hyp_29644 h_step_hyp_34924

theorem schemes_curves_prop_lem_154 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (h_step_hyp_42410 : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_12918 : IsSchemesCurvesPropPred52 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_40010 : IsSchemesCurvesPropPred46 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_10650 : IsSchemesCurvesPropPred66 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_6672 : IsSchemesCurvesPropPred14 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_42410)
    (h_step_hyp_46464 : IsSchemesCurvesPropPred36 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_43238 : IsSchemesCurvesPropPred4 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_46270 : IsSchemesCurvesPropPred34 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_452 : IsSchemesCurvesPropPred100 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_38642 : IsSchemesCurvesPropPred42 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_62310 : IsSchemesCurvesPropPred90 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_22350 : IdealClosedSuppStruct.{u}) (h_eq_hyp_2370 : IsIdealSchemeEqPred.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      SchemesCurvesNs48 k Y polynomial_rings_eq_lem_6492
        ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_126 (h_step_hyp_42410 k Y polynomial_rings_eq_lem_6492)) := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemes_curves_prop_of_scheme_lem_400 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492)
    (h_step_hyp_42410 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_12918 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_40010 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_10650 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_6672 k Y polynomial_rings_eq_lem_6492)
    (h_step_hyp_46464 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_43238 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_46270 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_452 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_38642 k Y polynomial_rings_eq_lem_6492)
    (h_step_hyp_62310 k Y polynomial_rings_eq_lem_6492) h_step_hyp_22350 h_eq_hyp_2370

end SchemesCurvesNs936

end
