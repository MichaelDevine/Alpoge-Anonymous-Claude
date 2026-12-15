import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Irred16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs308

variable (hinv : IdealSchemeStruct56) (A : ℕ → SchemesCurvesNs54.{u})
variable {P : ℕ → Prop}

theorem schemes_curves_eq_lem_3326 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hm : T.mult = 1) :
    SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = T.ideal := by
  have := core_arithmetic_eq_lem_15176.charZero
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  have := core_arithmetic_eq_lem_15176.smooth
  simp only [SchemesCurvesNs504.IsIdealIdealLePred, hm, SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_424, SchemesCurvesNs936.ideal_scheme_eq_lem_50,
    SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_156]

theorem schemes_curves_prop_lem_1076 (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) :
    AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid) :=
  SchemesCurvesNs504.schemes_curves_prop_lem_1234 T h.valid

private theorem schemes_curves_le_lem_402 (htune : SchemesCurvesStruct16.{u})
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      idealIdealDef_62 (SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176) x ≤ ((SchemesCurvesNs504.schemesCurvesDef_746 T : ℕ) : ℕ∞) := by
  have := core_arithmetic_eq_lem_15176.charZero
  have := core_arithmetic_eq_lem_15176.smooth
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  have hmax : IdealStruct26 T.ideal T.mult :=
    ⟨(schemes_curves_le_of_ideal_lem_22 T.ideal T.mult).mpr h_step_hyp_30152, coeff_ne_zero_of_val_lem⟩
  have h_eq_hyp_322 := htune.schemes_curves_eq_lem_1250.schemes_curves_prop_of_ideal_scheme_lem_544 T.base T.scheme T.schemesCurvesDef_52
    T.ideal T.mult core_arithmetic_eq_lem_15176.one_le_mult hmax (IsSchemesCurvesLePred40 T.mult) (abs_le_lem_1602 T.mult)
  have he0 : SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = idealIdealSchemeDef_16 T.base T.schemesCurvesDef_52 T.ideal T.mult := rfl
  have he : SchemesCurvesNs504.IsIdealIdealLePred T core_arithmetic_eq_lem_15176
      = idealIdealSchemeDef_10 T.base T.schemesCurvesDef_52 T.ideal T.mult (IsSchemesCurvesLePred40 T.mult) := by
    rw [he0, schemes_curves_eq_of_ideal_scheme_lem_424]
  have hm : SchemesCurvesNs504.schemesCurvesDef_746 T = IsSchemesCurvesLePred40 T.mult := rfl
  intro x
  rw [he, hm]
  exact (schemes_curves_le_of_ideal_lem_22 _ _).mp h_eq_hyp_322 x

theorem surj_prop_lem_52 (htune : SchemesCurvesStruct16.{u}) (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) :
    AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid) :=
  SchemesCurvesNs504.surj_prop_lem_26 T h.valid
    (SchemesCurvesNs680.schemes_curves_prop_lem_762 T h.valid
      (schemes_curves_le_lem_402 htune T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544 h.val_fld_3588))

theorem SchemesCurvesNs964.schemes_curves_prop_of_scheme_lem_324 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : SchemesCurvesNs964 f) :
    SchemesCurvesNs964 (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem SchemesCurvesNs964.schemes_curves_prop_of_scheme_lem_880 {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : SchemesCurvesNs964 g) :
    SchemesCurvesNs964 (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_628 {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : SchemesCurvesNs964 f') : SchemesCurvesNs964 f := by
  subst h
  exact hf

theorem schemes_curves_prop_of_scheme_lem_686 {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : SchemesCurvesNs964 g) {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (D : SchemesCurvesNs506 g t s) (i : ℕ) (hi : i ≤ t.length) :
    SchemesCurvesNs964 (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact schemes_curves_prop_of_scheme_lem_628 D.schemes_curves_eq_lem_1544
      (SchemesCurvesNs964.schemes_curves_prop_of_scheme_lem_880 t.isoZero.hom (g ≫ s.isoZero.inv)
        (SchemesCurvesNs964.schemes_curves_prop_of_scheme_lem_324 g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact SchemesCurvesNs680.schemes_curves_prop_of_scheme_lem_386 (D.pullback n hn) (ih hn.le)

theorem schemes_curves_prop_lem_1052 (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T)
    (d : SchemesCurvesNs430 T.scheme)
    (D : SchemesCurvesNs506 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_138.toSchemesCurvesNs174 d.schemesCurvesDef_28)
    (i : ℕ) (hi : i ≤ (schemesCurvesDef_60 hinv A T h.valid).length) :
    SchemesCurvesNs964
      (D.comp i ((schemesCurvesDef_60 hinv A T h.valid).schemes_curves_le_of_ideal_scheme_lem_50 hi)) :=
  schemes_curves_prop_of_scheme_lem_686
    (SchemesCurvesNs680.schemes_curves_prop_lem_316 T h.valid) D i
    ((schemesCurvesDef_60 hinv A T h.valid).schemes_curves_le_of_ideal_scheme_lem_50 hi)

theorem schemes_curves_prop_of_scheme_lem_328 (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : SchemesCurvesNs430 X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.schemesCurvesDef_28.length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.schemesCurvesDef_28.IsAbsEqPred4 i) :=
    schemes_curves_prop_of_scheme_lem_856 d.schemesCurvesDef_28 i hi'
  rwa [SchemesCurvesNs430.schemes_curves_eq_lem_2034] at h

theorem schemes_curves_le_lem_48 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (T : SchemesCurvesNs932.{u})
    (h : MatrixLinearNs104 P T) (d : SchemesCurvesNs430 T.scheme)
    (_hd : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_60 hinv A T h.valid).schemesCurvesDef_28 d.schemesCurvesDef_28) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (schemesCurvesDef_60 hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((schemesCurvesDef_60 hinv A T h.valid).obj i) := by
  have := h.valid.val_fld_6262
  have := h.valid.quasiCompact
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    schemes_curves_prop_of_scheme_lem_724 T.schemesCurvesDef_52
  have h_step_hyp_58940 := SchemesCurvesNs504.schemes_curves_prop_lem_1284 T h.valid
    (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544)
  have hvc : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs :=
    h_eq_hyp_2502.val_fld_5128 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544 h_step_hyp_58940
  have := hvc.val_fld_6262
  have := hvc.quasiCompact
  have : IsNoetherianRing ↑(CommRingCat.of (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme :=
    schemes_curves_prop_of_scheme_lem_724 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
  constructor
  · intro i hi
    have := schemes_curves_prop_of_scheme_lem_328 T.scheme d i hi
    infer_instance
  · intro i hi
    have := schemes_curves_prop_of_scheme_lem_328 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme
      (schemesCurvesDef_60 hinv A T h.valid).toSchemesCurvesNs430 i hi
    infer_instance

theorem schemes_curves_le_lem_216 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (T : SchemesCurvesNs932.{u})
    (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.ArtinGaloisNs56) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.IsAbsEqPred4 i)) :
    idealIdealDef_62 (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  h_eq_hyp_2502.schemes_curves_le_lem_106 T core_arithmetic_eq_lem_15176 h_step_hyp_30152 s i hi x

private theorem schemes_curves_eq_of_ideal_scheme_lem_284 {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    idealSchemeIdealDef_14 φ.inv J = J.comap φ.hom := by
  have h1 : (idealSchemeIdealDef_14 φ.inv J).comap φ.inv = J :=
    schemes_curves_eq_of_ideal_closed_lem_22 φ.inv J
  have h2 : ((idealSchemeIdealDef_14 φ.inv J).comap φ.inv).comap φ.hom = idealSchemeIdealDef_14 φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc idealSchemeIdealDef_14 φ.inv J = ((idealSchemeIdealDef_14 φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem scheme_prop_of_ideal_closed_lem (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.schemesCurvesDef_52 = q)
    (J : Y.IdealSheafData) (matrix_eq_zero_lem_168 : (T.subst Y q J []).CoreArithmeticModelNs)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) (idealSchemeIdealDef_14 ε J) []).CoreArithmeticModelNs ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) (idealSchemeIdealDef_14 ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have h_step_hyp_32868 : ε = (schemeClosedSchemeDef e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, scheme_eq_of_closed_lem_12]
  subst h_step_hyp_32868
  have h_step_hyp_12524 : AlgebraicGeometry.Smooth q := by
    have h := matrix_eq_zero_lem_168.smooth
    rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_762] at h
  have h_finite_hyp_4 : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := matrix_eq_zero_lem_168.val_fld_6262
    rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_762] at h
  have h_step_hyp_16742 : AlgebraicGeometry.QuasiCompact q := by
    have h := matrix_eq_zero_lem_168.quasiCompact
    rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_762] at h
  have h_step_hyp_59652 : SchemesCurvesNs420 J := by
    have h := matrix_eq_zero_lem_168.val_fld_2740
    rwa [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_38] at h
  have h_eq_hyp_322 : (Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52
      = (schemeClosedSchemeDef e).hom ≫ q := by
    rw [← hq, ← Category.assoc, scheme_eq_of_closed_lem_30]
  have h_step_hyp_30618 : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) := by
    rw [h_eq_hyp_322]
    infer_instance
  have h_finite_hyp_152 : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) := by
    rw [h_eq_hyp_322]
    infer_instance
  have h_step_hyp_19194 : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52) := by
    rw [h_eq_hyp_322]
    infer_instance
  have hnz : SchemesCurvesNs420 (idealSchemeIdealDef_14 (schemeClosedSchemeDef e).inv J) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_284 (schemeClosedSchemeDef e) J]
    exact schemes_curves_prop_of_ideal_scheme_lem_230 (schemeClosedSchemeDef e) J h_step_hyp_59652
  have hdim : schemeSchemeDef_8 ((Scheme.Hom.ker e).subscheme) = schemeSchemeDef_8 Y := by
    rw [scheme_le_lem_16, scheme_le_lem_16,
      schemes_curves_eq_lem_3760 (Scheme.homeoOfIso (schemeClosedSchemeDef e))]
  exact ⟨⟨core_arithmetic_eq_lem_15176.charZero, h_finite_hyp_152, hnz, core_arithmetic_eq_lem_15176.one_le_mult, h_step_hyp_19194, h_step_hyp_30618,
    ideal_prop_of_scheme_lem_2 ((Scheme.Hom.ker e).subschemeι ≫ T.schemesCurvesDef_52)⟩, hdim⟩

end SchemesCurvesNs308

end SchemesCurvesNs936

end
