import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)

def IsSuppLtPred2 : Prop :=
  ∀ i, i < S.mvpolyPolySuppDef → ∀ p : ↥(S.schemeDef_268 i),
    p ∈ (((S.idealSchemeDef_58 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) :
        Set ↥(S.schemeDef_268 i)) →
      (S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364).base p ∈
        ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def schemesCurvesDef_312 (j : ℕ) : S.schemeDef_206 j ⟶ Y :=
  Nat.rec (motive := fun j => S.schemeDef_206 j ⟶ Y) S.schemesCurvesDef_610.hom
    (fun j ih => S.schemesCurvesDef_22 j ≫ ih) j

@[simp] theorem schemes_curves_eq_lem_964 : S.schemesCurvesDef_312 0 = S.schemesCurvesDef_610.hom := rfl

@[simp] theorem schemes_curves_eq_lem_336 (j : ℕ) :
    S.schemesCurvesDef_312 (j + 1) = S.schemesCurvesDef_22 j ≫ S.schemesCurvesDef_312 j := rfl

theorem schemes_curves_eq_lem_3540 (h : S.IsSchemesCurvesLtPred8) (j : ℕ) :
    S.schemesCurvesDef_312 j = (S.schemesCurvesDef_326 h).schemesCurvesDef_52 j := by
  induction j with
  | zero =>
      show S.schemesCurvesDef_610.hom = (S.schemesCurvesDef_326 h).schemesCurvesDef_52 0
      rw [(S.schemesCurvesDef_326 h).schemes_curves_eq_lem_120]
      rfl
  | succ j ih =>
      have hb : (S.schemesCurvesDef_326 h).schemesCurvesDef_78 j = S.schemesCurvesDef_22 j := S.schemes_curves_eq_lem_1852 j
      rw [schemes_curves_eq_lem_336, ih, (S.schemesCurvesDef_326 h).schemes_curves_eq_lem_3602, hb]
      rfl

theorem schemes_curves_eq_lem_3802 (j : ℕ) :
    (coprod.inl : S.schemeDef_268 j ⟶ S.schemeDef_206 j) ≫ S.schemesCurvesDef_312 j =
      S.schemesCurvesDef_328 j ≫ S.schemesCurvesDef_364 := by
  induction j with
  | zero =>
      show (coprod.inl : S.schemeDef_268 0 ⟶ S.schemeDef_206 0) ≫ S.schemesCurvesDef_610.hom
          = 𝟙 (S.schemeDef_268 0) ≫ S.schemesCurvesDef_364
      rw [Category.id_comp, schemes_curves_eq_lem_3136]
  | succ j ih =>
      rw [schemes_curves_eq_lem_336, ← Category.assoc, S.schemes_curves_eq_lem_1814 j, Category.assoc, ih,
        schemes_curves_eq_lem_112, Category.assoc]

theorem schemes_curves_prop_lem_170 (h : S.IsSchemesCurvesLtPred8)
    (hc : S.IsSchemesCurvesEqPred244 h) : S.IsSuppLtPred2 := by
  intro i hi p hp
  have : AlgebraicGeometry.QuasiCompact (S.idealSchemeDef_58 i).subschemeι := inferInstance
  have : AlgebraicGeometry.QuasiCompact
      ((S.idealSchemeDef_58 i).subschemeι ≫ (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) :=
    inferInstance
  have hcomap : (S.idealSchemeDef_50 i).comap (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)
      = S.idealSchemeDef_58 i := by
    have hk := schemes_curves_eq_of_scheme_lem_694 (Y := S.schemeDef_40 i) (S.idealSchemeDef_58 i).subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι] at hk
    exact hk
  have hp2 : p ∈ ((S.idealSchemeDef_50 i).comap
      (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)).support := by
    rw [hcomap]
    exact hp
  have hp3 : (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i).base p
      ∈ (S.idealSchemeDef_50 i).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hp2
  have hmem := hc i hi _ hp3
  have e : (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i) ≫ (S.schemesCurvesDef_326 h).schemesCurvesDef_52 i
      = S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364 := by
    rw [← S.schemes_curves_eq_lem_3540 h i]
    exact S.schemes_curves_eq_lem_3802 i
  have key : ((S.schemesCurvesDef_326 h).schemesCurvesDef_52 i).base
      ((coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i).base p)
      = (S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364).base p :=
    congrArg (fun g : S.schemeDef_268 i ⟶ Y => g.base p) e
  rw [← key]
  exact hmem

end SchemesCurvesNs374

end SchemesCurvesNs936

end
