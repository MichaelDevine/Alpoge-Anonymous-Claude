import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def idealSchemeDef_102 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : SchemesCurvesNs932.{u} :=
  SchemesCurvesNs932.mk k X p I 1 E

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_774 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).base = k := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_1120 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).scheme = X := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_112 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).schemesCurvesDef_52 = p := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_152 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).ideal = I := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_984 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).mult = 1 := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_120 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).boundary = E := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_430 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (idealSchemeDef_102 k X p I E).dim = schemeSchemeDef_8 X := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_496 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (idealSchemeDef_102 k X p I E).schemeDef_36 Y q h
      = idealSchemeDef_102 k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_298 (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    (idealSchemeDef_102 k X p I E).CoreArithmeticModelNs where
  charZero := inferInstanceAs (CharZero k)
  val_fld_6262 := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  val_fld_2740 := hI
  one_le_mult := le_refl 1
  quasiCompact := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  val_fld_1686 := hE

def IdealSuppSchemeStruct4 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace SchemesCurvesNs706

def idealSchemeDef_6 (B : SchemesCurvesNs706.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : SchemesCurvesNs590 p I 1 E :=
  (B.coreArithmeticDef_190 (schemeSchemeDef_8 X)).prop_fld_2174 (idealSchemeDef_102 k X p I E)

theorem schemes_curves_eq_of_ideal_scheme_lem_408 (B : SchemesCurvesNs706.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.idealSchemeDef_6 k X p I E
      = (B.coreArithmeticDef_190 (schemeSchemeDef_8 X)).prop_fld_2174 (idealSchemeDef_102 k X p I E) := rfl

end SchemesCurvesNs706

def ClosedSchemeStruct10 (B : SchemesCurvesNs706.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → IsSchemePropPred12 p' j c →
    ∀ (I : X.IdealSheafData), SchemesCurvesNs420 I →
      SchemesCurvesNs420 (idealSchemeIdealDef_14 j I) →
      SchemesCurvesNs108 p ([] : List X.IdealSheafData) →
      SchemesCurvesNs108 p' ([] : List X'.IdealSheafData) →
      SchemesCurvesNs960 j (B.idealSchemeDef_6 k X p I []).toSchemesCurvesNs174
        (B.idealSchemeDef_6 k X' p' (idealSchemeIdealDef_14 j I) []).toSchemesCurvesNs174

namespace SchemesCurvesNs706

private theorem schemes_curves_eq_of_ideal_scheme_lem_888 (B : SchemesCurvesNs706.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : schemeSchemeDef_8 X ≤ N) :
    (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174
      = ((B.coreArithmeticDef_190 N).prop_fld_2174 (idealSchemeDef_102 k X p I E)).toSchemesCurvesNs174 := by
  have hs : (B.coreArithmeticDef_190 (schemeSchemeDef_8 X)).prop_fld_2174 (idealSchemeDef_102 k X p I E)
      = (B.coreArithmeticDef_190 N).prop_fld_2174 (idealSchemeDef_102 k X p I E) :=
    (B.core_arithmetic_eq_lem_19096 h (idealSchemeDef_102 k X p I E)
      (le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_430 k X p I E))).symm
  exact congrArg (fun s : (idealSchemeDef_102 k X p I E).ArtinGaloisNs56 => s.toSchemesCurvesNs174) hs

theorem schemes_curves_prop_of_ideal_scheme_lem_168 (B : SchemesCurvesNs706.{u}) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (h_step_hyp_50936 : SchemesCurvesNs108 p E) :
    IsIdealSuppLePred (B.idealSchemeDef_6 k X p I E) := by
  intro i hi J matrix_eq_zero_lem_168
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      (((B.idealSchemeDef_6 k X p I E).center i).subschemeι ≫ (B.idealSchemeDef_6 k X p I E).schemesCurvesDef_454 i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact (B.idealSchemeDef_6 k X p I E).schemes_curves_subset_lem_8 i hi
  exact h_integral_hyp_2 k ((B.idealSchemeDef_6 k X p I E).IsAbsEqPred4 i) ((B.idealSchemeDef_6 k X p I E).schemesCurvesDef_454 i)
    ((B.idealSchemeDef_6 k X p I E).center i) J matrix_eq_zero_lem_168

def idealSchemeDef_90 (B : SchemesCurvesNs706.{u}) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) : SchemesCurvesNs226 p I E :=
  (B.idealSchemeDef_6 k X p I E).schemesCurvesDef_138 (B.schemes_curves_prop_of_ideal_scheme_lem_168 h_integral_hyp_2 k X p I hI E hE)

def schemesCurvesDef_118 (B : SchemesCurvesNs706.{u}) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u}) :
    IdealSchemeStruct58.{u} :=
  fun k integrable_deriv_eq_of_cont_lem h_step_hyp_31608 X p ism tendsto_iff_of_inj_lem h_step_hyp_26476 I hI E hE =>
    @idealSchemeDef_90 B h_integral_hyp_2 k integrable_deriv_eq_of_cont_lem h_step_hyp_31608 X p ism tendsto_iff_of_inj_lem h_step_hyp_26476 I hI E hE

theorem schemes_curves_eq_of_ideal_scheme_lem_1028 (B : SchemesCurvesNs706.{u}) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    (B.schemesCurvesDef_118 h_integral_hyp_2 k X p I hI E hE).toSchemesCurvesNs174
      = (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174 :=
  SchemesCurvesNs590.schemes_curves_eq_lem_406 (B.idealSchemeDef_6 k X p I E)
    (B.schemes_curves_prop_of_ideal_scheme_lem_168 h_integral_hyp_2 k X p I hI E hE)

theorem schemes_curves_eq_of_ideal_scheme_lem_604 (B : SchemesCurvesNs706.{u}) (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    (B.schemesCurvesDef_118 h_integral_hyp_2 k X p I hI E hE).idealDef_48
      = (B.idealSchemeDef_6 k X p I E).idealDef_48 :=
  SchemesCurvesNs590.schemes_curves_eq_lem_2936 (B.idealSchemeDef_6 k X p I E)
    (B.schemes_curves_prop_of_ideal_scheme_lem_168 h_integral_hyp_2 k X p I hI E hE)

private theorem schemes_curves_prop_of_ideal_scheme_lem_124 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : SchemesCurvesNs420 (I.comap φ))
    (h_exp_le_hyp_114 : SchemesCurvesNs108 p' (E.map fun D => D.comap φ)) :
    SchemesCurvesNs566 φ
      (B.idealSchemeDef_6 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toSchemesCurvesNs174
      (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174 := by
  have hV := schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI E hE
  have hV' := schemes_curves_prop_of_ideal_scheme_lem_298 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_exp_le_hyp_114
  have h_eq_hyp_7576 : (idealSchemeDef_102 k X p I E).dim ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X') :=
    le_max_left _ _
  have h_step_hyp_49020 : (idealSchemeDef_102 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X') := le_max_right _ _
  rw [B.schemes_curves_eq_of_ideal_scheme_lem_888 k X p I E (le_max_left (schemeSchemeDef_8 X) (schemeSchemeDef_8 X')),
    B.schemes_curves_eq_of_ideal_scheme_lem_888 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))]
  exact @SchemesCurvesNs734.schemes_curves_prop_of_scheme_lem_346
    (fun d => d ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))
    ((B.coreArithmeticDef_190 (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))).prop_fld_2174)
    ((B.coreArithmeticDef_190 (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))).prop_fld_462)
    (B.core_arithmetic_le_lem_1882 hB (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X')))
    (idealSchemeDef_102 k X p I E) hV h_eq_hyp_7576 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' h_step_hyp_49020

private theorem schemes_curves_prop_of_ideal_scheme_lem_356 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : SchemesCurvesNs420 (I.comap φ))
    (h_exp_le_hyp_114 : SchemesCurvesNs108 p' (E.map fun D => D.comap φ)) :
    SchemesCurvesNs138 φ
      (B.idealSchemeDef_6 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toSchemesCurvesNs174
      (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174 := by
  have hV := schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI E hE
  have hV' := schemes_curves_prop_of_ideal_scheme_lem_298 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_exp_le_hyp_114
  have h_eq_hyp_7576 : (idealSchemeDef_102 k X p I E).dim ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X') :=
    le_max_left _ _
  have h_step_hyp_49020 : (idealSchemeDef_102 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X') := le_max_right _ _
  rw [B.schemes_curves_eq_of_ideal_scheme_lem_888 k X p I E (le_max_left (schemeSchemeDef_8 X) (schemeSchemeDef_8 X')),
    B.schemes_curves_eq_of_ideal_scheme_lem_888 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))]
  exact @SchemesCurvesNs734.schemes_curves_prop_of_surj_scheme_lem
    (fun d => d ≤ max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))
    ((B.coreArithmeticDef_190 (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))).prop_fld_2174)
    ((B.coreArithmeticDef_190 (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X'))).prop_fld_462)
    (B.core_arithmetic_le_lem_1882 hB (max (schemeSchemeDef_8 X) (schemeSchemeDef_8 X')))
    (idealSchemeDef_102 k X p I E) hV h_eq_hyp_7576 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' h_step_hyp_49020

private theorem schemes_curves_prop_of_ideal_scheme_lem_12 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    (hI' : SchemesCurvesNs420
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))))
    (h_exp_le_hyp_114 : SchemesCurvesNs108 (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))) :
    SchemesCurvesNs566 (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))
      (B.idealSchemeDef_6 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))).toSchemesCurvesNs174
      (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174 := by
  have hV := schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI E hE
  have hV' := schemes_curves_prop_of_ideal_scheme_lem_298 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
    (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114
  have h_eq_hyp_7576 : (idealSchemeDef_102 k X p I E).dim
      ≤ max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))) :=
    le_max_left _ _
  have h_step_hyp_49020 : (idealSchemeDef_102 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))).dim
      ≤ max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))) :=
    le_max_right _ _
  rw [B.schemes_curves_eq_of_ideal_scheme_lem_888 k X p I E
      (le_max_left (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f)))),
    B.schemes_curves_eq_of_ideal_scheme_lem_888 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (le_max_right (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))))]
  exact (B.core_arithmetic_le_lem_1882 hB
      (max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))))).schemes_curves_prop_lem_362
    (idealSchemeDef_102 k X p I E) hV h_eq_hyp_7576 K f hV' h_step_hyp_49020

private theorem schemes_curves_prop_of_ideal_scheme_lem_46 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))]
    (hI' : SchemesCurvesNs420
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))))
    (h_exp_le_hyp_114 : SchemesCurvesNs108 (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))) :
    SchemesCurvesNs138 (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))
      (B.idealSchemeDef_6 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))).toSchemesCurvesNs174
      (B.idealSchemeDef_6 k X p I E).toSchemesCurvesNs174 := by
  have hV := schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI E hE
  have hV' := schemes_curves_prop_of_ideal_scheme_lem_298 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
    (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114
  have h_eq_hyp_7576 : (idealSchemeDef_102 k X p I E).dim
      ≤ max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))) :=
    le_max_left _ _
  have h_step_hyp_49020 : (idealSchemeDef_102 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))).dim
      ≤ max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))) :=
    le_max_right _ _
  rw [B.schemes_curves_eq_of_ideal_scheme_lem_888 k X p I E
      (le_max_left (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f)))),
    B.schemes_curves_eq_of_ideal_scheme_lem_888 K (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f)))
      (le_max_right (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))))]
  exact (B.core_arithmetic_le_lem_1882 hB
      (max (schemeSchemeDef_8 X)
        (schemeSchemeDef_8 (CategoryTheory.Limits.pullback p
          (schemesCurvesDef_646 k K f))))).schemes_curves_prop_lem_828
    (idealSchemeDef_102 k X p I E) hV h_eq_hyp_7576 K f hV' h_step_hyp_49020

private theorem schemes_curves_eq_of_ideal_scheme_lem_1016 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    (B.idealSchemeDef_6 k X p I E).idealDef_48 = ⊤ := by
  have hV := schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI E hE
  have hP : (idealSchemeDef_102 k X p I E).dim ≤ schemeSchemeDef_8 X := le_refl _
  have hres : SchemesCurvesNs590.IsSchemesCurvesIffPred30 (B.idealSchemeDef_6 k X p I E) :=
    (B.core_arithmetic_le_lem_1882 hB (schemeSchemeDef_8 X)).schemes_curves_prop_of_ideal_scheme_lem_80 (idealSchemeDef_102 k X p I E) hV hP
  have h1 : SchemesCurvesNs936.IsIdealAbsIdealIffPred2 (B.idealSchemeDef_6 k X p I E).idealDef_48 1 = ∅ :=
    (SchemesCurvesNs590.schemes_curves_iff_lem_168 (B.idealSchemeDef_6 k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ SchemesCurvesNs936.IsIdealAbsIdealIffPred2 (B.idealSchemeDef_6 k X p I E).idealDef_48 1 :=
    (supp_iff_of_ideal_lem_2 (B.idealSchemeDef_6 k X p I E).idealDef_48 x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem schemes_curves_prop_lem_1036 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u}) (h_eq_hyp_2418 : ClosedSchemeStruct10.{u} B) :
    SchemesCurvesNs956 (B.schemesCurvesDef_118 h_integral_hyp_2) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ h_le_hyp_1098 c hc hcc I hI hIX h_log_sum_mem_hyp_16 h_step_hyp_42726
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k S pS I hI [] h_log_sum_mem_hyp_16,
      B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X p (idealSchemeIdealDef_14 j I) hIX [] h_step_hyp_42726]
    exact h_eq_hyp_2418 k S X pS p j h_le_hyp_1098 c hc hcc I hI hIX h_log_sum_mem_hyp_16 h_step_hyp_42726
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_exp_le_hyp_114
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 K
        (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114,
      B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X p I hI E hE]
    exact B.schemes_curves_prop_of_ideal_scheme_lem_12 hB k X p I hI E hE K f hI' h_exp_le_hyp_114
  val_fld_6256 := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_exp_le_hyp_114
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 K
        (CategoryTheory.Limits.pullback p (schemesCurvesDef_646 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemesCurvesDef_646 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114,
      B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X p I hI E hE]
    exact B.schemes_curves_prop_of_ideal_scheme_lem_46 hB k X p I hI E hE K f hI' h_exp_le_hyp_114
  val_fld_4564 := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_604 h_integral_hyp_2 k X p I hI E hE]
    exact B.schemes_curves_eq_of_ideal_scheme_lem_1016 hB k X p I hI E hE
  val_fld_6136 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' h_exp_le_hyp_114
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_exp_le_hyp_114,
      B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X p I hI E hE]
    exact B.schemes_curves_prop_of_ideal_scheme_lem_124 hB k X p I hI E hE X' p' φ hφ hI' h_exp_le_hyp_114
  val_fld_3690 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' h_exp_le_hyp_114
    rw [B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_exp_le_hyp_114,
      B.schemes_curves_eq_of_ideal_scheme_lem_1028 h_integral_hyp_2 k X p I hI E hE]
    exact B.schemes_curves_prop_of_ideal_scheme_lem_356 hB k X p I hI E hE X' p' φ hφ hI' h_exp_le_hyp_114

end SchemesCurvesNs706

end SchemesCurvesNs936
