import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_4 {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs138 g t s) (hg : g = g') :
    SchemesCurvesNs138 g' t s := by
  subst hg
  exact h

theorem SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_592 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X} (h : SchemesCurvesNs138 g t s) (ht : t = t') :
    SchemesCurvesNs138 g t' s := by
  subst ht
  exact h

theorem SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_56 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s s' : SchemesCurvesNs174 X} (h : SchemesCurvesNs138 g t s) (hs : s = s') :
    SchemesCurvesNs138 g t s' := by
  subst hs
  exact h

theorem SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_10 {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : SchemesCurvesNs174 Q} {s : SchemesCurvesNs174 X}
    (hu : SchemesCurvesNs138 (φ ≫ h) u s) :
    SchemesCurvesNs138 φ u (s.schemeDef_66 h) := by
  have ht : SchemesCurvesNs138 h (s.schemeDef_66 h) s :=
    schemes_curves_prop_of_scheme_lem_712 s h
  have hw : SchemesCurvesNs138 φ ((s.schemeDef_66 h).schemeDef_66 φ) (s.schemeDef_66 h) :=
    schemes_curves_prop_of_scheme_lem_712 (s.schemeDef_66 h) φ
  have hwc : SchemesCurvesNs138 (φ ≫ h) ((s.schemeDef_66 h).schemeDef_66 φ) s := hw.comp ht
  exact hw.schemes_curves_prop_of_scheme_lem_502 (hwc.convex_measure_mem_lem_14 hu)

theorem schemes_curves_iff_of_ideal_surj_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h matrix_eq_zero_lem_168
    apply h
    rw [matrix_eq_zero_lem_168, htop]
  · intro matrix_eq_zero_lem_168 h
    apply matrix_eq_zero_lem_168
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace SchemesCurvesNs308

theorem schemes_curves_prop_of_ideal_lem_4 {T₁ T₂ : SchemesCurvesNs932.{u}} (hT : T₁ = T₂)
    (h_finite_hyp_20 : AlgebraicGeometry.LocallyOfFiniteType T₁.schemesCurvesDef_52)
    (h_finite_hyp_44 : AlgebraicGeometry.LocallyOfFiniteType T₂.schemesCurvesDef_52)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := h_finite_hyp_44;
      SchemesCurvesNs646 T₂.base T₂.schemesCurvesDef_52 T₂.ideal T₂.mult H₂) :
    haveI := h_finite_hyp_20;
      SchemesCurvesNs646 T₁.base T₁.schemesCurvesDef_52 T₁.ideal T₁.mult H₁ := by
  subst hT
  have h_mem_hyp_2294 : H₁ = H₂ := eq_of_heq hH
  subst h_mem_hyp_2294
  exact h

theorem schemes_curves_prop_of_ideal_lem_178 {T₁ T₂ : SchemesCurvesNs932.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : SchemesCurvesNs108 T₂.schemesCurvesDef_52 L₂) :
    SchemesCurvesNs108 T₁.schemesCurvesDef_52 L₁ := by
  subst hT
  have h_step_hyp_41426 : L₁ = L₂ := eq_of_heq hL
  subst h_step_hyp_41426
  exact h

theorem schemes_curves_eq_of_scheme_lem_558 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    IsIdealAbsIdealIffPred2 (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases core_arithmetic_eq_lem_15176
    assumption
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := by
    cases core_arithmetic_eq_lem_15176
    assumption
  rw [schemes_curves_eq_of_ideal_scheme_lem_246 T.base T.schemesCurvesDef_52 h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem schemes_curves_le_of_ideal_lem_74 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim ≤ S.dim :=
  h_eq_hyp_2502.val_fld_4482 S hV s.schemesCurvesDef_138 s.length le_rfl

private theorem schemes_curves_eq_of_ideal_lem_134 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (T₁ T₂ : SchemesCurvesNs932.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hS : S.dim ≤ T₁.dim)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep h_step_hyp_32892 : ℕ) :
    SchemesCurvesNs346.idealDef_188 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S s extra keep h_step_hyp_32892 =
      SchemesCurvesNs346.idealDef_188 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S s extra keep h_step_hyp_32892 := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52)
  · have h1 : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (schemes_curves_le_of_ideal_lem_74 h_eq_hyp_2502 S hV s hft extra keep) hS
    exact (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_520 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S s extra keep h_step_hyp_32892
        hft h1).trans
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_520 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S s extra keep h_step_hyp_32892
        hft (le_trans h1 hdim)).symm
  · exact (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_386 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S s extra
        keep h_step_hyp_32892 hft).trans
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_386 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S s extra
        keep h_step_hyp_32892 hft).symm

private theorem schemes_curves_eq_lem_2802 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (T₁ T₂ : SchemesCurvesNs932.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    SchemesCurvesNs346.idealAbsDef_2 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S j =
      SchemesCurvesNs346.idealAbsDef_2 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S j := by
  induction j with
  | zero =>
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S,
      SchemesCurvesNs504.schemes_curves_eq_lem_340 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S]
  | succ n ih =>
    rw [SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S n,
      SchemesCurvesNs504.schemes_curves_eq_lem_2236 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S n, ih]
    exact schemes_curves_eq_of_ideal_lem_134 h_eq_hyp_2502 hinv A T₁ T₂ hdim S hV hS
      (SchemesCurvesNs346.idealAbsDef_2 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S n) [] 0 n

theorem schemes_curves_eq_of_ideal_lem_20 (h_eq_hyp_2502 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) (T₁ T₂ : SchemesCurvesNs932.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    SchemesCurvesNs346.idealDef_50 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S H =
      SchemesCurvesNs346.idealDef_50 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S H := by
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112 hinv T₁ (IsSchemesCurvesLePred2 A T₁) S H,
    SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_112 hinv T₂ (IsSchemesCurvesLePred2 A T₂) S H,
    schemes_curves_eq_lem_2802 h_eq_hyp_2502 hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact schemes_curves_eq_of_ideal_lem_134 h_eq_hyp_2502 hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem schemes_curves_prop_of_ideal_lem_342 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56)
    {S₁ S₂ : SchemesCurvesNs932.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (SchemesCurvesNs346.idealDef_50 hinv T rc S₁ H₁).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_50 hinv T rc S₂ H₂).schemesCurvesDef_138.toSchemesCurvesNs174 := by
  subst hS
  have h_mem_hyp_2294 : H₁ = H₂ := eq_of_heq hH
  subst h_mem_hyp_2294
  exact HEq.refl _

def IsSchemesCurvesPropPred24 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) (d : SchemesCurvesNs430 T.scheme),
    SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
        (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28 d.schemesCurvesDef_28 →
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

def IsSurjEqPred (P : ℕ → Prop) : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T),
    AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid) ∧
      AlgebraicGeometry.Flat (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)

def IsSchemesCurvesEqPred290 : Prop :=
  ∀ T : SchemesCurvesNs932.{u}, T.CoreArithmeticModelNs → (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs

def IsSchemesCurvesEqPred310 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ d : SchemesCurvesNs430 T.scheme,
    d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary →
      d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

theorem schemes_curves_prop_lem_1020 {hinv : IdealSchemeStruct56.{u}} {P : ℕ → Prop}
    {A : ℕ → SchemesCurvesNs54.{u}} {B : SchemesCurvesNs54.{u}}
    (hd : SchemesCurvesStruct248 hinv P A B) : IsSchemesCurvesPropPred24 hinv P A := by
  intro T h d hpb
  have hm : d.SchemesCurvesNs808 T.schemesCurvesDef_52 (SchemesCurvesNs504.IsIdealIdealLePred T h.valid)
      (SchemesCurvesNs504.schemesCurvesDef_746 T) T.boundary := hd.schemes_curves_eq_lem_3018 T h d hpb
  exact ((schemes_curves_iff_lem_92 hinv P A B hd T h d).1).mpr hm

theorem schemes_curves_prop_lem_276 {hinv : IdealSchemeStruct56.{u}} {P : ℕ → Prop}
    {A : ℕ → SchemesCurvesNs54.{u}} {B : SchemesCurvesNs54.{u}}
    (hd : SchemesCurvesStruct248 hinv P A B) : IsSurjEqPred.{u} P := by
  intro T h
  exact ⟨hd.surj_prop_lem_26 T h, hd.prop_fld_1158 T h⟩

theorem schemes_curves_prop_lem_1660 {hinv : IdealSchemeStruct56.{u}} {P : ℕ → Prop}
    {A : ℕ → SchemesCurvesNs54.{u}} {B : SchemesCurvesNs54.{u}}
    (hd : SchemesCurvesStruct248 hinv P A B) : IsSchemesCurvesEqPred290.{u} := by
  intro T hT
  exact hd.prop_fld_614 T hT

theorem schemes_curves_prop_lem_42 {hinv : IdealSchemeStruct56.{u}} {P : ℕ → Prop}
    {A : ℕ → SchemesCurvesNs54.{u}} {B : SchemesCurvesNs54.{u}}
    (hd : SchemesCurvesStruct248 hinv P A B) : IsSchemesCurvesEqPred310.{u} := by
  intro T core_arithmetic_eq_lem_15176 d hm
  exact hd.prop_fld_1404 T core_arithmetic_eq_lem_15176 d T.ideal T.mult hm

theorem MatrixLinearNs104.ideal_eq_lem_144 {P : ℕ → Prop} {T : SchemesCurvesNs932.{u}} (h : MatrixLinearNs104 P T)
    (htv : IsSchemesCurvesEqPred290.{u}) : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.val_fld_4430
  · exact h.schemes_curves_prop_of_ideal_scheme_lem_544
  · exact h.val_fld_3588

theorem schemes_curves_prop_lem_904 {hinv : IdealSchemeStruct56.{u}} {P : ℕ → Prop}
    {A : ℕ → SchemesCurvesNs54.{u}} (h_eq_hyp_2502 : SchemesCurvesNs356 hinv P A)
    (hdesc : IsSchemesCurvesPropPred24 hinv P A) (htv : IsSchemesCurvesEqPred290.{u}) (htm : IsSchemesCurvesEqPred310.{u})
    (T : SchemesCurvesNs932.{u}) (h : MatrixLinearNs104 P T) :
    ∃ d : SchemesCurvesNs430 T.scheme,
      SchemesCurvesNs138
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid)
          (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid hinv
            (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).schemesCurvesDef_28 d.schemesCurvesDef_28 ∧
        (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 = d.schemesCurvesDef_28 := by
  obtain ⟨d0, core_arithmetic_exists_lem_828⟩ := h_eq_hyp_2502.core_arithmetic_eq_lem_21702 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv)
  obtain ⟨d, h_step_hyp_29722⟩ :=
    SchemesCurvesNs504.schemes_curves_eq_lem_2192
      (T := SchemesCurvesNs346.schemesCurvesDef_4 T)
      (S := SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid)
      (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid)
      (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid hinv
        (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T)))
      ⟨d0, core_arithmetic_exists_lem_828⟩
  have hpb : SchemesCurvesNs138
      (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid)
      (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv).valid hinv
        (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).schemesCurvesDef_28 d.schemesCurvesDef_28 :=
    SchemesCurvesNs504.schemes_curves_prop_lem_1510 _ _ h_step_hyp_29722
  have hm0 : d.SchemesCurvesNs808 (SchemesCurvesNs346.schemesCurvesDef_4 T).schemesCurvesDef_52 (SchemesCurvesNs346.schemesCurvesDef_4 T).ideal
      (SchemesCurvesNs346.schemesCurvesDef_4 T).mult (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary :=
    hdesc (SchemesCurvesNs346.schemesCurvesDef_4 T) (h.ideal_eq_lem_144 htv) d hpb
  have hm : d.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [schemes_curves_eq_lem_990,
    SchemesCurvesNs504.schemes_curves_prop_lem_806 hinv T (IsSchemesCurvesLePred2 A T) h.valid h.schemes_curves_ne_lem_32
      (h.ideal_eq_lem_144 htv).valid d h_step_hyp_29722]
  exact SchemesCurvesNs504.schemes_curves_eq_lem_1196 T d hm

theorem schemes_curves_prop_of_scheme_lem_742 (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) {T₁ T₂ : SchemesCurvesNs932.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.CoreArithmeticModelNs) (hv₂ : T₂.CoreArithmeticModelNs) (d : SchemesCurvesNs430 T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : SchemesCurvesNs174 Z)
    (polynomialRingsDef_1086 : ∀ e : SchemesCurvesNs430 T₂.scheme,
      SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T₂ hv₂)
          (SchemesCurvesNs504.schemesCurvesDef_376 T₂ hv₂ hinv (IsSchemesCurvesLePred2 A T₂)).schemesCurvesDef_28 e.schemesCurvesDef_28 →
        SchemesCurvesNs138 ψ e.schemesCurvesDef_28 w)
    (hd : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 T₁ hv₁)
      (SchemesCurvesNs504.schemesCurvesDef_376 T₁ hv₁ hinv (IsSchemesCurvesLePred2 A T₁)).schemesCurvesDef_28 d.schemesCurvesDef_28) :
    SchemesCurvesNs138 (eqToHom (congrArg SchemesCurvesNs932.scheme hT) ≫ ψ) d.schemesCurvesDef_28 w := by
  cases hT
  have h : SchemesCurvesNs138 ψ d.schemesCurvesDef_28 w := polynomialRingsDef_1086 d hd
  refine h.schemes_curves_prop_of_scheme_lem_4 ?_
  simp

end SchemesCurvesNs308

end SchemesCurvesNs936

end
