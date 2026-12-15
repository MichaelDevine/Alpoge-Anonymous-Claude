import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936BasicIdealScheme64
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs736

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
  {p : Y ⟶ Spec (CommRingCat.of k)}

private theorem schemes_curves_eq_of_scheme_lem_712 (G : SchemesCurvesNs736 k Y p) {A' : Scheme.{u}}
    (q : A' ⟶ Spec (CommRingCat.of k)) (τ : G.schemeDef_56 ⟶ A')
    (hτ : τ ≫ q = G.idealSchemeDef_48) :
    (G.emb ≫ τ) ≫ q = p := by
  rw [Category.assoc, hτ, G.comp_eq]

def polynomialRingsDef_32 (G : SchemesCurvesNs736 k Y p) (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    SchemesCurvesNs736 k Y p :=
  idealClosedDef_2 A' q (G.emb ≫ τ) det_exists_lem_30 (schemes_curves_eq_of_scheme_lem_712 G q τ hτ) h_step_hyp_59650

@[simp]
theorem schemes_curves_prop_of_ideal_closed_lem_8 (G : SchemesCurvesNs736 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.schemeDef_56 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    (G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemeDef_56 = A' := rfl

@[simp]
theorem schemes_curves_prop_of_ideal_closed_lem_6 (G : SchemesCurvesNs736 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.schemeDef_56 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    (G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).idealSchemeDef_48 = q := rfl

@[simp]
theorem schemes_curves_prop_of_ideal_closed_lem_26 (G : SchemesCurvesNs736 k Y p) (A' : Scheme.{u})
    [AlgebraicGeometry.IsAffine A'] (q : A' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth q] [AlgebraicGeometry.LocallyOfFiniteType q]
    [AlgebraicGeometry.QuasiCompact q] (τ : G.schemeDef_56 ⟶ A')
    [AlgebraicGeometry.IsClosedImmersion τ] (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    (G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).emb = G.emb ≫ τ := rfl

private theorem scheme_eq_of_closed_lem_28 {coreArithmeticDef_1412 A A' : Scheme.{u}} (e : coreArithmeticDef_1412 ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion e] (σ : A ⟶ A') :
    idealSchemeIdealDef_14 σ (Scheme.Hom.ker e) = Scheme.Hom.ker (e ≫ σ) :=
  (Scheme.Hom.ker_comp e σ).symm

theorem schemes_curves_prop_of_closed_scheme_lem_60 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsSchemePropPred12 q τ c) :
    SchemesCurvesNs960 τ (G.schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470
      ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470 := by
  have h_step_hyp_6472 : idealSchemeIdealDef_14 τ (Scheme.Hom.ker G.emb) = Scheme.Hom.ker (G.emb ≫ τ) :=
    scheme_eq_of_closed_lem_28 G.emb τ
  have matrix_eq_zero_lem_168 : SchemesCurvesNs420 (idealSchemeIdealDef_14 τ (Scheme.Hom.ker G.emb)) := by
    rw [h_step_hyp_6472]; exact det_exists_lem_30
  have key : ∀ (J : A'.IdealSheafData) (hJ' : SchemesCurvesNs420 J),
      J = Scheme.Hom.ker (G.emb ≫ τ) →
      SchemesCurvesNs960 τ (G.schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470
        (WittSubspaceNs1056 k A' q J hJ' ([] : List A'.IdealSheafData) h_step_hyp_59650).toSchemesCurvesNs174 →
      SchemesCurvesNs960 τ (G.schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470
        ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).schemesCurvesDef_470 := by
    rintro J hJ' rfl h
    exact h
  exact key _ matrix_eq_zero_lem_168 h_step_hyp_6472
    (hAlg.pushforward k G.schemeDef_56 A' G.idealSchemeDef_48 q τ hτ c hc hcodim
      (Scheme.Hom.ker G.emb) G.val_fld_4150 matrix_eq_zero_lem_168 G.val_fld_760 h_step_hyp_59650)

theorem schemes_curves_prop_of_scheme_lem_844 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (hw : SchemeStruct58 WittSubspaceNs1056)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsSchemePropPred12 q τ c) :
    (schemeDef_78 WittSubspaceNs1056 hw k Y p G).SchemesCurvesNs26
      (schemeDef_78 WittSubspaceNs1056 hw k Y p (G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650)) := by
  have P : SchemesCurvesNs444 (G.schemesCurvesDef_384 WittSubspaceNs1056)
      ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056) :=
    @SchemesCurvesNs444.schemesCurvesDef_432 k _ _ Y _ p _ (G.schemesCurvesDef_384 WittSubspaceNs1056)
      ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056) τ
      (inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)) rfl
      (schemes_curves_prop_of_closed_scheme_lem_60 G WittSubspaceNs1056 hAlg A' q τ hτ det_exists_lem_30 h_step_hyp_59650 c hc hcodim)
  exact P.schemes_curves_prop_lem_340 (hw k Y p G) (hw k Y p (G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650))

private theorem schemes_curves_prop_of_closed_scheme_lem_54 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    (G.schemesCurvesDef_384 WittSubspaceNs1056).emb ≫
        (show (G.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 ⟶
            ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 from τ) =
      ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).emb := rfl

private theorem schemes_curves_prop_of_closed_scheme_lem_72 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u})
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData)) :
    AlgebraicGeometry.IsClosedImmersion
      (show (G.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 ⟶
          ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 from τ) :=
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion τ)

def closedSchemeDef_2 [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsSchemePropPred12 q τ c) :
    SchemesCurvesNs444 (G.schemesCurvesDef_384 WittSubspaceNs1056)
      ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056) :=
  @SchemesCurvesNs444.schemesCurvesDef_432 k _ _ Y _ p _ (G.schemesCurvesDef_384 WittSubspaceNs1056)
    ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056) τ
    (schemes_curves_prop_of_closed_scheme_lem_72 G WittSubspaceNs1056 A' q τ hτ det_exists_lem_30 h_step_hyp_59650)
    (schemes_curves_prop_of_closed_scheme_lem_54 G WittSubspaceNs1056 A' q τ hτ det_exists_lem_30 h_step_hyp_59650)
    (schemes_curves_prop_of_closed_scheme_lem_60 G WittSubspaceNs1056 hAlg A' q τ hτ det_exists_lem_30 h_step_hyp_59650 c hc hcodim)

theorem schemes_curves_prop_of_closed_scheme_lem [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (G : SchemesCurvesNs736 k Y p) (WittSubspaceNs1056 : IdealSchemeStruct58.{u}) (hAlg : SchemesCurvesNs956 WittSubspaceNs1056)
    (A' : Scheme.{u}) [AlgebraicGeometry.IsAffine A']
    (q : A' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] [AlgebraicGeometry.QuasiCompact q]
    (τ : G.schemeDef_56 ⟶ A') [AlgebraicGeometry.IsClosedImmersion τ]
    (hτ : τ ≫ q = G.idealSchemeDef_48)
    (det_exists_lem_30 : SchemesCurvesNs420 (G.emb ≫ τ).ker)
    (h_step_hyp_59650 : SchemesCurvesNs108 q ([] : List A'.IdealSheafData))
    (c : ℕ) (hc : 1 ≤ c) (hcodim : IsSchemePropPred12 q τ c) :
    (G.closedSchemeDef_2 WittSubspaceNs1056 hAlg A' q τ hτ det_exists_lem_30 h_step_hyp_59650 c hc hcodim).val_fld_4550 =
      (show (G.schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 ⟶
          ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056).schemeDef_56 from τ) :=
  @SchemesCurvesNs444.schemes_curves_eq_lem_2340 k _ _ Y _ p _ (G.schemesCurvesDef_384 WittSubspaceNs1056)
    ((G.polynomialRingsDef_32 A' q τ hτ det_exists_lem_30 h_step_hyp_59650).schemesCurvesDef_384 WittSubspaceNs1056) τ
    (schemes_curves_prop_of_closed_scheme_lem_72 G WittSubspaceNs1056 A' q τ hτ det_exists_lem_30 h_step_hyp_59650)
    (schemes_curves_prop_of_closed_scheme_lem_54 G WittSubspaceNs1056 A' q τ hτ det_exists_lem_30 h_step_hyp_59650)
    (schemes_curves_prop_of_closed_scheme_lem_60 G WittSubspaceNs1056 hAlg A' q τ hτ det_exists_lem_30 h_step_hyp_59650 c hc hcodim)

end SchemesCurvesNs736

end SchemesCurvesNs936

end
