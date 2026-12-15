import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart82
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart40
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_104 (A : IdealSchemeStruct58.{u}) (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I J : X.IdealSheafData) (hIJ : I = J)
    (hI : SchemesCurvesNs420 I) (matrix_eq_zero_lem_168 : SchemesCurvesNs420 J)
    (E : List X.IdealSheafData) (hE h_exp_le_hyp_114 : SchemesCurvesNs108 p E) :
    (A k X p I hI E hE).toSchemesCurvesNs174 = (A k X p J matrix_eq_zero_lem_168 E h_exp_le_hyp_114).toSchemesCurvesNs174 := by
  subst hIJ
  rfl

private theorem schemes_curves_prop_of_scheme_lem_500 {X X' : Scheme.{u}} {φ : X' ⟶ X}
    {s1 s2 : SchemesCurvesNs174 X'} {t : SchemesCurvesNs174 X} (h : s1 = s2) (H : SchemesCurvesNs566 φ s1 t) :
    SchemesCurvesNs566 φ s2 t := by
  subst h
  exact H

theorem schemes_curves_prop_of_scheme_lem_782
    (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : SchemesCurvesNs736 k Y p) (D' : SchemesCurvesNs736 k Y' p')
    (φ : D'.schemeDef_56 ⟶ D.schemeDef_56) [AlgebraicGeometry.Smooth φ] (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.idealSchemeDef_48 = D'.idealSchemeDef_48)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    SchemesCurvesNs566 ψ (schemeDef_78 A hw k Y' p' D')
      (schemeDef_78 A hw k Y p D) := by
  have : AlgebraicGeometry.Flat φ := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have det_exists_lem_30 : D'.emb.ker = D.emb.ker.comap φ :=
    schemes_curves_eq_of_scheme_lem_1090 hsq.flip
  have hI' : SchemesCurvesNs420 (D.emb.ker.comap φ) := det_exists_lem_30 ▸ D'.val_fld_4150
  have h_exp_le_hyp_114 : SchemesCurvesNs108 D'.idealSchemeDef_48
      (List.map (fun Z => Z.comap φ) ([] : List D.schemeDef_56.IdealSheafData)) := D'.val_fld_760
  have h0 := hA.val_fld_6136 k D.schemeDef_56 D.idealSchemeDef_48 D.emb.ker
      D.val_fld_4150 [] D.val_fld_760 D'.schemeDef_56 D'.idealSchemeDef_48 φ hφ hI' h_exp_le_hyp_114
  have hpb : SchemesCurvesNs566 φ (D'.schemesCurvesDef_384 A).schemesCurvesDef_470 (D.schemesCurvesDef_384 A).schemesCurvesDef_470 := by
    rw [SchemesCurvesNs736.schemes_curves_eq_lem_4060, SchemesCurvesNs736.schemes_curves_eq_lem_4060]
    exact schemes_curves_prop_of_scheme_lem_500
      (schemes_curves_eq_of_ideal_scheme_lem_104 A k D'.schemeDef_56 D'.idealSchemeDef_48
        (D.emb.ker.comap φ) D'.emb.ker det_exists_lem_30.symm hI' _ [] h_exp_le_hyp_114 _) h0
  have h_step_hyp_3170 : AlgebraicGeometry.Flat
      (show (D'.schemesCurvesDef_384 A).schemeDef_56 ⟶ (D.schemesCurvesDef_384 A).schemeDef_56 from φ) :=
    (inferInstance : AlgebraicGeometry.Flat φ)
  rw [schemes_curves_eq_of_scheme_lem_934, schemes_curves_eq_of_scheme_lem_934]
  exact (schemesCurvesDef_164 (D.schemesCurvesDef_384 A) (D'.schemesCurvesDef_384 A) φ ψ
    hsq.flip hpb).schemes_curves_prop_lem_300 _ _

theorem schemes_curves_prop_lem_454
    (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A) (hw : SchemeStruct58 A) :
    SchemesCurvesNs868.SchemeStruct2 (schemeDef_78 A hw) := by
  intro k _ _ Y Y' p p' _ _ _ _ _ _ _ _ D D' φ _ ψ hφ hsq
  exact schemes_curves_prop_of_scheme_lem_782 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

theorem schemes_curves_prop_of_scheme_lem_88
    (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : SchemesCurvesNs736 k Y p) (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (injDef p K)]
    (det_exists_lem_30 : SchemesCurvesNs420 (D.schemesCurvesDef_440 K).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 (schemeDef_236 D.idealSchemeDef_48 K)
      ([] : List (injDef D.idealSchemeDef_48 K).IdealSheafData)) :
    haveI : AlgebraicGeometry.IsAffine (injDef p K) := schemes_curves_prop_lem_76 p K
    haveI : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 p K) :=
      schemes_curves_finite_of_scheme_lem_6 p K
    haveI : AlgebraicGeometry.QuasiCompact (schemeDef_236 p K) :=
      schemes_curves_prop_of_scheme_lem_688 p K
    SchemesCurvesNs138 (schemeDef_130 p K)
      (schemeDef_78 A hw K (injDef p K) (schemeDef_236 p K)
        (D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650))
      (schemeDef_78 A hw k Y p D) := by
  have : AlgebraicGeometry.IsAffine (injDef p K) := schemes_curves_prop_lem_76 p K
  have : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 p K) :=
    schemes_curves_finite_of_scheme_lem_6 p K
  have : AlgebraicGeometry.QuasiCompact (schemeDef_236 p K) :=
    schemes_curves_prop_of_scheme_lem_688 p K
  have : AlgebraicGeometry.IsAffine (injDef D.idealSchemeDef_48 K) :=
    SchemesCurvesNs736.schemes_curves_prop_lem_742 D K
  have : AlgebraicGeometry.Smooth (schemeDef_236 D.idealSchemeDef_48 K) :=
    SchemesCurvesNs736.schemes_curves_prop_lem_816 D K
  have : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_236 D.idealSchemeDef_48 K) :=
    SchemesCurvesNs736.schemes_curves_finite_lem_30 D K
  have : AlgebraicGeometry.QuasiCompact (schemeDef_236 D.idealSchemeDef_48 K) :=
    SchemesCurvesNs736.schemes_curves_prop_lem_56 D K
  have : AlgebraicGeometry.Flat (schemeDef_130 D.idealSchemeDef_48 K) := inferInstance
  have : AlgebraicGeometry.Surjective (schemeDef_130 p K) := inferInstance
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact (D.schemesCurvesDef_440 K) := inferInstance
  show SchemesCurvesNs138 (schemeDef_130 p K)
      (schemeDef_78 A hw K (injDef p K) (schemeDef_236 p K)
        (D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650))
      (schemeDef_78 A hw k Y p D)
  have h_step_hyp_51502 : (D.schemesCurvesDef_440 K).ker
      = D.emb.ker.comap (schemeDef_130 D.idealSchemeDef_48 K) :=
    schemes_curves_eq_of_scheme_lem_1090 (D.schemes_curves_prop_lem_852 K).flip
  have hI' : SchemesCurvesNs420 (D.emb.ker.comap (schemeDef_130 D.idealSchemeDef_48 K)) :=
    h_step_hyp_51502 ▸ det_exists_lem_30
  have h_exp_le_hyp_114 : SchemesCurvesNs108 (schemeDef_236 D.idealSchemeDef_48 K)
      (List.map (fun Z => Z.comap (schemeDef_130 D.idealSchemeDef_48 K))
        ([] : List D.schemeDef_56.IdealSheafData)) := h_step_hyp_59650
  have h0 := hA.base_change k D.schemeDef_56 D.idealSchemeDef_48 D.emb.ker D.val_fld_4150
      [] D.val_fld_760 K (algebraMap k K) hI' h_exp_le_hyp_114
  have hpb : SchemesCurvesNs566 (schemeDef_130 D.idealSchemeDef_48 K)
      ((D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 A).schemesCurvesDef_470
      (D.schemesCurvesDef_384 A).schemesCurvesDef_470 := by
    rw [SchemesCurvesNs736.schemes_curves_eq_lem_4060, SchemesCurvesNs736.schemes_curves_eq_lem_4060]
    exact schemes_curves_prop_of_scheme_lem_500
      (schemes_curves_eq_of_ideal_scheme_lem_104 A K (injDef D.idealSchemeDef_48 K)
        (schemeDef_236 D.idealSchemeDef_48 K)
        (D.emb.ker.comap (schemeDef_130 D.idealSchemeDef_48 K)) (D.schemesCurvesDef_440 K).ker
        h_step_hyp_51502.symm hI' _ [] h_exp_le_hyp_114 _) h0
  have h_step_hyp_3170 : AlgebraicGeometry.Flat
      (show ((D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 A).schemeDef_56 ⟶
          (D.schemesCurvesDef_384 A).schemeDef_56 from schemeDef_130 D.idealSchemeDef_48 K) :=
    (inferInstance : AlgebraicGeometry.Flat (schemeDef_130 D.idealSchemeDef_48 K))
  rw [schemes_curves_eq_of_scheme_lem_934, schemes_curves_eq_of_scheme_lem_934]
  refine SchemesCurvesNs566.schemes_curves_prop_of_surj_scheme_lem_10 ?_ ?_
  · exact (schemesCurvesDef_164 (D.schemesCurvesDef_384 A)
      ((D.idealDef_232 K det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 A) (schemeDef_130 D.idealSchemeDef_48 K)
      (schemeDef_130 p K) (D.schemes_curves_prop_lem_852 K).flip hpb).schemes_curves_prop_lem_300 _ _
  · intro i hi
    exact SchemesCurvesNs174.schemes_curves_ne_lem_44 ((D.schemesCurvesDef_384 A).schemesCurvesDef_326 _) hi

theorem schemes_curves_prop_lem_1432
    (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A) (hw : SchemeStruct58 A) :
    SchemesCurvesNs868.SchemeStruct76 (schemeDef_78 A hw) := by
  intro k _ _ Y p _ _ _ _ D K _ _ _ _ det_exists_lem_30 h_step_hyp_59650
  exact schemes_curves_prop_of_scheme_lem_88 A hA hw k Y p D K det_exists_lem_30 h_step_hyp_59650

end SchemesCurvesNs936
