import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart77
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs406

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_hyp_28916 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_28916]
  {S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} {S' : SchemesCurvesNs560 k' Y' h_step_hyp_28916}

private theorem scheme_eq_of_ideal_lem_20 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem schemes_curves_eq_lem_3598 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.idealDef_92 j =
      (S.idealDef_92 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) := by
  have h1 : S'.idealDef_184 j
      = (S.idealDef_184 (F.reindex j)).comap (F.matrixDef_676 j hj.le) := F.center_eq j hj
  have h2 : F.schemesCurvesDef_54 j hj.le ≫ S.IsSchemesCurvesLePred14 (F.reindex j)
      = S'.IsSchemesCurvesLePred14 j ≫ F.matrixDef_676 j hj.le := F.schemes_curves_eq_lem_1564 j hj.le
  calc S'.idealDef_92 j = (S'.idealDef_184 j).comap (S'.IsSchemesCurvesLePred14 j) := rfl
    _ = ((S.idealDef_184 (F.reindex j)).comap (F.matrixDef_676 j hj.le)).comap (S'.IsSchemesCurvesLePred14 j) := by
        rw [h1]
    _ = (S.idealDef_184 (F.reindex j)).comap (S'.IsSchemesCurvesLePred14 j ≫ F.matrixDef_676 j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.idealDef_184 (F.reindex j)).comap
          (F.schemesCurvesDef_54 j hj.le ≫ S.IsSchemesCurvesLePred14 (F.reindex j)) := by rw [h2]
    _ = ((S.idealDef_184 (F.reindex j)).comap (S.IsSchemesCurvesLePred14 (F.reindex j))).comap
          (F.schemesCurvesDef_54 j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.idealDef_92 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) := rfl

theorem schemes_curves_eq_lem_1708 (F : SchemesCurvesNs406 S S') (j : ℕ) (hj : j < S'.mvpolyPolySuppDef) :
    S'.idealSchemeDef_58 j =
      (S.idealSchemeDef_58 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) := by
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (F.schemesCurvesDef_54 j hj.le) := F.schemes_curves_prop_lem_1552 j hj.le
  have h_step_hyp_30736 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 (F.reindex j)) :=
    S.schemes_curves_prop_lem_1428 (F.reindex j) (F.schemes_curves_le_lem_102 hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.schemesCurvesDef_792 (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.schemesCurvesDef_54 j hj.le ∣_ S.schemesCurvesDef_792 (F.reindex j))
      ((F.schemesCurvesDef_54 j hj.le ⁻¹ᵁ S.schemesCurvesDef_792 (F.reindex j)).ι)
      (S.schemesCurvesDef_792 (F.reindex j)).ι (F.schemesCurvesDef_54 j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := schemes_curves_eq_of_ideal_scheme_lem_1066 hpb
      ((S.idealDef_92 (F.reindex j)).comap (S.schemesCurvesDef_792 (F.reindex j)).ι)
  have htrace : S'.idealDef_92 j
      = (S.idealDef_92 (F.reindex j)).comap (F.schemesCurvesDef_54 j hj.le) :=
    F.schemes_curves_eq_lem_3598 j hj
  have hcomap :
      ((S.idealDef_92 (F.reindex j)).comap (S.schemesCurvesDef_792 (F.reindex j)).ι).comap
          (F.schemesCurvesDef_54 j hj.le ∣_ S.schemesCurvesDef_792 (F.reindex j))
        = (S'.idealDef_92 j).comap
            ((F.schemesCurvesDef_54 j hj.le ⁻¹ᵁ S.schemesCurvesDef_792 (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.scheme_eq_lem_4 j, S.scheme_eq_lem_4 (F.reindex j),
    ← scheme_eq_of_ideal_lem_20 (S'.schemesCurvesDef_792 j).ι, ← scheme_eq_of_ideal_lem_20 (S.schemesCurvesDef_792 (F.reindex j)).ι,
    F.schemes_curves_eq_lem_560 j hj, key, hcomap]

end SchemesCurvesNs406

end SchemesCurvesNs936

end
