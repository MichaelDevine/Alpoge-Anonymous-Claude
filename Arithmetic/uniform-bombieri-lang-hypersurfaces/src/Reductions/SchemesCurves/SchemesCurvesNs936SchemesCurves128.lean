import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart33
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart82
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs406
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct72
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private def schemesCurvesDef_128 (k : Type u) [Field k] {N M : Type u} (σ : N ≃ M) :
    schemeDef_222 k M ≅ schemeDef_222 k N where
  hom := AffineSpace.reindex σ (Spec (CommRingCat.of k))
  inv := AffineSpace.reindex σ.symm (Spec (CommRingCat.of k))
  hom_inv_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.apply_symm_apply]
      simp
  inv_hom_id := by
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
        AffineSpace.reindex_appTop_coord, Equiv.symm_apply_apply]
      simp

private def schemesCurvesDef_154 (n m : ℕ) :
    ULift.{u, 0} (Fin (n + m)) ≃ ULift.{u, 0} (Fin n ⊕ Fin m) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans Equiv.ulift.symm)

private theorem schemes_curves_finite_lem_34 (k : Type u) [Field k] (N : Type u)
    [Finite N] : AlgebraicGeometry.LocallyOfFiniteType (schemesCurvesDef_584 k N) := by
  unfold schemesCurvesDef_584
  infer_instance

private theorem schemes_curves_prop_lem_1544 (k : Type u) [Field k] (N : Type u) :
    AlgebraicGeometry.QuasiCompact (schemesCurvesDef_584 k N) := by
  unfold schemesCurvesDef_584
  infer_instance

private theorem irred_prop_lem_12 (k : Type u) [Field k] (N : Type u) :
    IrreducibleSpace ↥(schemeDef_222 k N) := by
  have : IrreducibleSpace ↥(Spec (CommRingCat.of k)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_100 {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : CategoryTheory.IsIso f) :
    AlgebraicGeometry.Flat f := by
  have := hf
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  infer_instance

private theorem schemes_curves_eq_of_ideal_scheme_lem_104 (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (k : Type u) [Field k]
    [CharZero k] (X : Scheme.{u}) (q : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (I J : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (matrix_eq_zero_lem_168 : SchemesCurvesNs420 J) (E F : List X.IdealSheafData) (hE : SchemesCurvesNs108 q E)
    (hF : SchemesCurvesNs108 q F) (hIJ : I = J) (hEF : E = F) :
    (WittSubspaceNs1056 k X q I hI E hE).toSchemesCurvesNs174 = (WittSubspaceNs1056 k X q J matrix_eq_zero_lem_168 F hF).toSchemesCurvesNs174 := by
  subst hIJ
  subst hEF
  rfl

theorem schemes_curves_prop_lem_30 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u)
    [Field k] (n m : ℕ) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m))) := by
  have hs : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + m)))) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_560 k (n + m)
  have h : AffineSpace.reindex (schemesCurvesDef_154 n m) (Spec (CommRingCat.of k)) ≫
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin (n + m))) =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)) := by
    simp [schemesCurvesDef_584]
  have : CategoryTheory.IsIso (AffineSpace.reindex (schemesCurvesDef_154 n m) (Spec (CommRingCat.of k))) :=
    ⟨AffineSpace.reindex (schemesCurvesDef_154 n m).symm (Spec (CommRingCat.of k)),
      (schemesCurvesDef_128 k (schemesCurvesDef_154 n m)).hom_inv_id,
      (schemesCurvesDef_128 k (schemesCurvesDef_154 n m)).inv_hom_id⟩
  have hiso : AlgebraicGeometry.Smooth
      (AffineSpace.reindex (schemesCurvesDef_154 n m) (Spec (CommRingCat.of k))) :=
    inferInstance
  rw [← h]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) _ _ hiso hs

theorem schemes_curves_prop_of_scheme_lem_450 (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (hw : SchemeStruct58 WittSubspaceNs1056) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : SchemesCurvesNs736 k Y p)
    (Φ : D.schemeDef_56 ≅ D'.schemeDef_56) (hΦ : Φ.hom ≫ D'.idealSchemeDef_48 = D.idealSchemeDef_48)
    (h_eq_hyp_2418 : D.emb ≫ Φ.hom = D'.emb) :
    (schemeDef_78 WittSubspaceNs1056 hw k Y p D).SchemesCurvesNs26 (schemeDef_78 WittSubspaceNs1056 hw k Y p D') := by
  have : AlgebraicGeometry.QuasiCompact D.emb := inferInstance
  have : AlgebraicGeometry.QuasiCompact D'.emb := inferInstance
  have hiso : CategoryTheory.IsIso Φ.inv := ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have : AlgebraicGeometry.Flat Φ.inv := schemes_curves_prop_of_scheme_lem_100 Φ.inv hiso
  have : AlgebraicGeometry.Smooth Φ.inv := inferInstance
  have hsq : D'.emb ≫ Φ.inv = D.emb := by
    rw [← h_eq_hyp_2418, Category.assoc, Φ.hom_inv_id, Category.comp_id]
  have h_step_hyp_22190 : IsPullback (𝟙 Y) D'.emb D.emb Φ.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hsq]⟩
  have det_exists_lem_30 : D'.emb.ker = D.emb.ker.comap Φ.inv := schemes_curves_eq_of_scheme_lem_1090 h_step_hyp_22190
  have h_step_hyp_8690 : Φ.inv ≫ D.idealSchemeDef_48 = D'.idealSchemeDef_48 := by
    rw [← hΦ, ← Category.assoc, Φ.inv_hom_id, Category.id_comp]
  have hI' : SchemesCurvesNs420 (D.emb.ker.comap Φ.inv) := by
    rw [← det_exists_lem_30]
    exact D'.val_fld_4150
  have h_eq_hyp_7212 := hAlg.val_fld_6136 k D.schemeDef_56 D.idealSchemeDef_48 D.emb.ker
    D.val_fld_4150 ([] : List D.schemeDef_56.IdealSheafData) D.val_fld_760
    D'.schemeDef_56 D'.idealSchemeDef_48 Φ.inv h_step_hyp_8690 hI' D'.val_fld_760
  have hseq : (WittSubspaceNs1056 k D'.schemeDef_56 D'.idealSchemeDef_48 D'.emb.ker D'.val_fld_4150
        ([] : List D'.schemeDef_56.IdealSheafData) D'.val_fld_760).toSchemesCurvesNs174 =
      (WittSubspaceNs1056 k D'.schemeDef_56 D'.idealSchemeDef_48 (D.emb.ker.comap Φ.inv) hI'
        (List.map (fun Z => Z.comap Φ.inv) ([] : List D.schemeDef_56.IdealSheafData))
        D'.val_fld_760).toSchemesCurvesNs174 :=
    schemes_curves_eq_of_ideal_scheme_lem_104 WittSubspaceNs1056 k D'.schemeDef_56 D'.idealSchemeDef_48 _ _ _ _ _ _ _ _ det_exists_lem_30 rfl
  have h_step_hyp_33740 : SchemesCurvesNs566 Φ.inv (D'.schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470
      (D.schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470 := by
    rw [SchemesCurvesNs736.schemes_curves_eq_lem_4060, SchemesCurvesNs736.schemes_curves_eq_lem_4060, hseq]
    exact h_eq_hyp_7212
  have h_step_hyp_5312 : IsPullback (𝟙 Y) (D'.schemesCurvesDef_384 WittSubspaceNs1056).emb (D.schemesCurvesDef_384 WittSubspaceNs1056).emb Φ.inv :=
    h_step_hyp_22190
  have h_step_hyp_11786 : CategoryTheory.IsIso
      (show (D'.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 ⟶ (D.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 from Φ.inv) :=
    ⟨Φ.hom, Φ.inv_hom_id, Φ.hom_inv_id⟩
  have h_step_hyp_13282 : AlgebraicGeometry.Flat
      (show (D'.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 ⟶ (D.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 from Φ.inv) :=
    schemes_curves_prop_of_scheme_lem_100 _ h_step_hyp_11786
  have hres : SchemesCurvesNs566 (𝟙 Y) (schemeDef_78 WittSubspaceNs1056 hw k Y p D')
      (schemeDef_78 WittSubspaceNs1056 hw k Y p D) :=
    SchemesCurvesNs406.schemes_curves_prop_lem_300
      (schemesCurvesDef_164 (D.schemesCurvesDef_384 WittSubspaceNs1056) (D'.schemesCurvesDef_384 WittSubspaceNs1056) Φ.inv (𝟙 Y)
        h_step_hyp_5312 h_step_hyp_33740) (hw k Y p D) (hw k Y p D')
  exact (schemes_curves_prop_of_scheme_lem_620 _ _ hres
    (schemes_curves_prop_lem_862 WittSubspaceNs1056 hw k Y p D)).symm

def ClosedSchemeStruct : Prop :=
  ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) (q : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] (c : ℕ),
    SchemesCurvesNs408 q τ c → IsSchemePropPred12 q τ c

def SchemesCurvesStruct234 : Prop :=
  ∀ (k : Type u) [Field k] (n m : ℕ),
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (schemesCurvesDef_814 k n m) m ∧
      SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
        (schemesCurvesDef_276 k n m) n

theorem schemes_curves_prop_of_scheme_lem_834 (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (hw : SchemeStruct58 WittSubspaceNs1056) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hcmp : ClosedSchemeStruct4.{u}) (h_step_hyp_55714 : ClosedSchemeStruct.{u})
    (matrixLinearDef_1242 : SchemesCurvesStruct234.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] (D D' : SchemesCurvesNs736 k Y p)
    (P : SchemesCurvesNs562 D) (P' : SchemesCurvesNs562 D') :
    (schemeDef_78 WittSubspaceNs1056 hw k Y p D).SchemesCurvesNs26 (schemeDef_78 WittSubspaceNs1056 hw k Y p D') := by
  have hsA : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_560 k P.dim
  have h_step_hyp_57362 : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) :=
    polynomial_rings_eq_of_mvpoly_poly_lem_560 k P'.dim
  have hsB : AlgebraicGeometry.Smooth
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))) :=
    schemes_curves_prop_lem_30 polynomial_rings_eq_of_mvpoly_poly_lem_560 k P.dim P'.dim
  have := schemes_curves_finite_lem_34 k (ULift.{u, 0} (Fin P.dim))
  have := schemes_curves_finite_lem_34 k (ULift.{u, 0} (Fin P'.dim))
  have := schemes_curves_finite_lem_34 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := schemes_curves_prop_lem_1544 k (ULift.{u, 0} (Fin P.dim))
  have := schemes_curves_prop_lem_1544 k (ULift.{u, 0} (Fin P'.dim))
  have := schemes_curves_prop_lem_1544 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have := irred_prop_lem_12 k (ULift.{u, 0} (Fin P.dim))
  have := irred_prop_lem_12 k (ULift.{u, 0} (Fin P'.dim))
  have := irred_prop_lem_12 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))
  have h_closed_hyp_72 : AlgebraicGeometry.IsClosedImmersion (schemesCurvesDef_814 k P.dim P'.dim) :=
    closed_prop_lem_10 k P.dim P'.dim
  have h_closed_hyp_94 : AlgebraicGeometry.IsClosedImmersion (schemesCurvesDef_276 k P.dim P'.dim) :=
    closed_prop_lem_34 k P.dim P'.dim
  have : AlgebraicGeometry.IsClosedImmersion (D.emb ≫ P.toAffine) := inferInstance
  have : AlgebraicGeometry.IsClosedImmersion (D'.emb ≫ P'.toAffine) := inferInstance
  have h_step_hyp_11152 : SchemesCurvesNs420 (Scheme.Hom.ker (D.emb ≫ P.toAffine)) :=
    scheme_prop_of_closed_irred_lem D.emb P.toAffine D.val_fld_4150
  have h_step_hyp_42480 : SchemesCurvesNs420 (Scheme.Hom.ker (D'.emb ≫ P'.toAffine)) :=
    scheme_prop_of_closed_irred_lem D'.emb P'.toAffine D'.val_fld_4150
  have h_step_hyp_20950 : SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim)))
      ([] : List (schemeDef_222 k (ULift.{u, 0} (Fin P.dim))).IdealSheafData) :=
    ideal_prop_of_scheme_lem_2 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim)))
  have h_step_hyp_20218 : SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim)))
      ([] : List (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim))).IdealSheafData) :=
    ideal_prop_of_scheme_lem_2 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim)))
  have h_step_hyp_40336 : SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      ([] : List
        (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim))).IdealSheafData) :=
    ideal_prop_of_scheme_lem_2 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
  have h_step_hyp_2914 : IsSchemePropPred12 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim)))
      P.toAffine P.val_fld_4398 :=
    h_step_hyp_55714 k D.schemeDef_56 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.val_fld_4398
      P.val_fld_1810
  have h_step_hyp_14228 : IsSchemePropPred12 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim)))
      P'.toAffine P'.val_fld_4398 :=
    h_step_hyp_55714 k D'.schemeDef_56 (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.val_fld_4398
      P'.val_fld_1810
  have h_step_hyp_51736 : SchemesCurvesNs420
      (Scheme.Hom.ker ((D.emb ≫ P.toAffine) ≫ schemesCurvesDef_814 k P.dim P'.dim)) :=
    scheme_prop_of_closed_irred_lem (D.emb ≫ P.toAffine) (schemesCurvesDef_814 k P.dim P'.dim) h_step_hyp_11152
  have h_step_hyp_18202 : SchemesCurvesNs420
      (Scheme.Hom.ker ((D'.emb ≫ P'.toAffine) ≫ schemesCurvesDef_276 k P.dim P'.dim)) :=
    scheme_prop_of_closed_irred_lem (D'.emb ≫ P'.toAffine) (schemesCurvesDef_276 k P.dim P'.dim) h_step_hyp_42480
  have h_step_hyp_2268 : IsSchemePropPred12
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_814 k P.dim P'.dim) P'.dim :=
    h_step_hyp_55714 k (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
      (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_814 k P.dim P'.dim) P'.dim (matrixLinearDef_1242 k P.dim P'.dim).1
  have h_step_hyp_63386 : IsSchemePropPred12
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_276 k P.dim P'.dim) P.dim :=
    h_step_hyp_55714 k (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
      (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_276 k P.dim P'.dim) P.dim (matrixLinearDef_1242 k P.dim P'.dim).2
  have h_closed_hyp_52 : AlgebraicGeometry.IsClosedImmersion
      (show (D.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
            (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.val_fld_4614
            h_step_hyp_11152 h_step_hyp_20950).schemeDef_56 ⟶
          schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        schemesCurvesDef_814 k P.dim P'.dim) :=
    closed_prop_lem_10 k P.dim P'.dim
  have h_closed_hyp_16 : AlgebraicGeometry.IsClosedImmersion
      (show (D'.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
            (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.val_fld_4614
            h_step_hyp_42480 h_step_hyp_20218).schemeDef_56 ⟶
          schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)) from
        schemesCurvesDef_276 k P.dim P'.dim) :=
    closed_prop_lem_34 k P.dim P'.dim
  have e1 := D.schemes_curves_prop_of_scheme_lem_844 WittSubspaceNs1056 hAlg hw
    (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
    (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.val_fld_4614 h_step_hyp_11152 h_step_hyp_20950
    P.val_fld_4398 P.prop_fld_708 h_step_hyp_2914
  have e2 := (D.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.val_fld_4614 h_step_hyp_11152
      h_step_hyp_20950).schemes_curves_prop_of_scheme_lem_844 WittSubspaceNs1056 hAlg hw
      (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_814 k P.dim P'.dim) (schemes_curves_eq_lem_706 k P.dim P'.dim) h_step_hyp_51736 h_step_hyp_40336
      P'.dim P'.finrank_le_lem_336 h_step_hyp_2268
  have h_step_hyp_50370 := D'.schemes_curves_prop_of_scheme_lem_844 WittSubspaceNs1056 hAlg hw
    (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
    (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.val_fld_4614 h_step_hyp_42480
    h_step_hyp_20218 P'.val_fld_4398 P'.prop_fld_708 h_step_hyp_14228
  have h_finrank_eq_hyp_16 := (D'.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.val_fld_4614 h_step_hyp_42480
      h_step_hyp_20218).schemes_curves_prop_of_scheme_lem_844 WittSubspaceNs1056 hAlg hw
      (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
      (schemesCurvesDef_276 k P.dim P'.dim) (schemes_curves_eq_lem_2390 k P.dim P'.dim) h_step_hyp_18202 h_step_hyp_40336
      P.dim P.finrank_le_lem_336 h_step_hyp_63386
  have hc1 : (D.emb ≫ P.toAffine) ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim)) = p := by
    rw [Category.assoc, P.val_fld_4614, D.comp_eq]
  have norm_le_lem_26 : (D'.emb ≫ P'.toAffine) ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim)) = p := by
    rw [Category.assoc, P'.val_fld_4614, D'.comp_eq]
  obtain ⟨Φ, h_le_hyp_2018, h_eq_hyp_5178⟩ :=
    hcmp k Y p P.dim P'.dim (D.emb ≫ P.toAffine) (D'.emb ≫ P'.toAffine) hc1 norm_le_lem_26
  have h_eq_hyp_9540 : (D.emb ≫ P.toAffine) ≫ schemesCurvesDef_814 k P.dim P'.dim =
      AffineSpace.homOfVector p (schemeDef_86 P.dim P'.dim (D.emb ≫ P.toAffine)) :=
    schemes_curves_eq_of_scheme_lem_834 P.dim P'.dim p (D.emb ≫ P.toAffine) hc1
  have h_eq_hyp_3616 : (D'.emb ≫ P'.toAffine) ≫ schemesCurvesDef_276 k P.dim P'.dim =
      AffineSpace.homOfVector p (schemeDef_6 P.dim P'.dim (D'.emb ≫ P'.toAffine)) :=
    schemes_curves_eq_of_scheme_lem_734 P.dim P'.dim p (D'.emb ≫ P'.toAffine) norm_le_lem_26
  have hfin : ((D.emb ≫ P.toAffine) ≫ schemesCurvesDef_814 k P.dim P'.dim) ≫ Φ.hom =
      (D'.emb ≫ P'.toAffine) ≫ schemesCurvesDef_276 k P.dim P'.dim := by
    rw [h_eq_hyp_9540, h_eq_hyp_3616]
    exact h_eq_hyp_5178
  have matrix_linear_eq_lem_9940 := schemes_curves_prop_of_scheme_lem_450 WittSubspaceNs1056 hAlg hw k Y p
    ((D.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim)))
        (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim))) P.toAffine P.val_fld_4614 h_step_hyp_11152
        h_step_hyp_20950).polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemesCurvesDef_814 k P.dim P'.dim) (schemes_curves_eq_lem_706 k P.dim P'.dim) h_step_hyp_51736 h_step_hyp_40336)
    ((D'.polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P'.dim)))
        (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P'.dim))) P'.toAffine P'.val_fld_4614 h_step_hyp_42480
        h_step_hyp_20218).polynomialRingsDef_32 (schemeDef_222 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemesCurvesDef_584 k (ULift.{u, 0} (Fin P.dim ⊕ Fin P'.dim)))
        (schemesCurvesDef_276 k P.dim P'.dim) (schemes_curves_eq_lem_2390 k P.dim P'.dim) h_step_hyp_18202 h_step_hyp_40336)
    Φ h_le_hyp_2018 hfin
  exact e1.trans (e2.trans (matrix_linear_eq_lem_9940.trans (h_step_hyp_50370.trans h_finrank_eq_hyp_16).symm))

theorem schemes_curves_prop_lem_110 (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (hw : SchemeStruct58 WittSubspaceNs1056) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hcmp : ClosedSchemeStruct4.{u}) (h_step_hyp_55714 : ClosedSchemeStruct.{u})
    (matrixLinearDef_1242 : SchemesCurvesStruct234.{u}) :
    (schemeDef_78 WittSubspaceNs1056 hw).SchemeStruct84 := by
  intro k _ _ Y p _ _ _ _ D D' P P'
  exact schemes_curves_prop_of_scheme_lem_834 WittSubspaceNs1056 hAlg hw polynomial_rings_eq_of_mvpoly_poly_lem_560 hcmp h_step_hyp_55714 matrixLinearDef_1242 k Y p D D' P P'

end SchemesCurvesNs936

end
