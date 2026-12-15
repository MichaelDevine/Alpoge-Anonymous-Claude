import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs654

variable {X X' : Scheme.{u}}

def absDef_290 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (n + 1) => f n + 1

@[simp] theorem schemes_curves_eq_zero_lem_118 (f : ℕ → ℕ) : absDef_290 f 0 = 0 := rfl

@[simp] theorem schemes_curves_eq_lem_570 (f : ℕ → ℕ) (n : ℕ) : absDef_290 f (n + 1) = f n + 1 := rfl

def IsSchemesCurvesNePred2 (f : ℕ → ℕ) : ℕ → ℕ := fun j => f j + 1

@[simp] theorem ideal_eq_lem_48 (f : ℕ → ℕ) (j : ℕ) : IsSchemesCurvesNePred2 f j = f j + 1 := rfl

private theorem schemes_curves_eq_of_ideal_lem_234 (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (d : SchemesCurvesNs430 X) : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 0 = X :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_2034 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0).trans
    (SchemesCurvesNs430.schemes_curves_eq_lem_1728 Z IsConvexMeasureExistsPred82 d)

private theorem schemes_curves_eq_of_ideal_lem_288 (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (d : SchemesCurvesNs430 X) (n : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 (n + 1) = d.schemesCurvesDef_28.IsAbsEqPred4 n :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_2034 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (n + 1)).trans
    ((SchemesCurvesNs430.schemes_curves_eq_lem_490 Z IsConvexMeasureExistsPred82 d n).trans (SchemesCurvesNs430.schemes_curves_eq_lem_2034 d n).symm)

private theorem schemes_curves_eq_of_ideal_lem_190 (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (d : SchemesCurvesNs430 X) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length = d.schemesCurvesDef_28.length + 1 := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_1652, SchemesCurvesNs430.schemes_curves_eq_lem_1514, SchemesCurvesNs430.schemes_curves_eq_lem_1652]

private theorem schemes_curves_le_of_ideal_lem_96 (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (d : SchemesCurvesNs430 X) (n : ℕ)
    (h : n + 1 ≤ (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length) : n ≤ d.schemesCurvesDef_28.length := by
  rw [schemes_curves_eq_of_ideal_lem_190] at h
  omega

private def IsAbsIdealLePred {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) :
    ∀ j : ℕ, j ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length →
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.IsAbsEqPred4 j ⟶
        (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 (absDef_290 c.idx j))
  | 0, _ =>
      eqToHom (schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d).symm
  | (n + 1), h =>
      eqToHom (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n) ≫
        c.map n (schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx n)).symm

private theorem schemes_curves_eq_of_ideal_lem_252 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) :
    absDef_290 c.idx (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length =
      (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length := by
  rw [schemes_curves_eq_of_ideal_lem_190, schemes_curves_eq_of_ideal_lem_190, schemes_curves_eq_lem_570, c.val_fld_276]

private theorem schemes_curves_lt_of_ideal_lem_20 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    absDef_290 c.idx j < (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length := by
  have hlen' := schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
  have hlen := schemes_curves_eq_of_ideal_lem_190 Z IsConvexMeasureExistsPred82 d
  rw [hlen'] at hj
  rw [hlen]
  cases j with
  | zero =>
      simp only [schemes_curves_eq_zero_lem_118]
      omega
  | succ n =>
      have hn : n < d'.schemesCurvesDef_28.length := by omega
      have hc := c.prop_fld_948 n hn
      simp only [schemes_curves_eq_lem_570]
      omega

private theorem schemes_curves_lt_of_ideal_lem_10 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (h_ne_hyp_400 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    absDef_290 c.idx j < absDef_290 c.idx (j + 1) := by
  cases j with
  | zero =>
      simp only [schemes_curves_eq_zero_lem_118, schemes_curves_eq_lem_570]
      omega
  | succ n =>
      have hn : n < d'.schemesCurvesDef_28.length := by
        rw [schemes_curves_eq_of_ideal_lem_190] at hj
        omega
      have core_arithmetic_exists_lem_630 : c.idx n < c.idx (n + 1) := c.prop_fld_1242 n hn
      simp only [schemes_curves_eq_lem_570]
      omega

private theorem schemes_curves_eq_of_ideal_scheme_lem_610 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (n : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).proj (n + 1) = d.proj n := by
  induction n with
  | zero =>
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0,
        SchemesCurvesNs430.schemes_curves_eq_lem_4080 Z IsConvexMeasureExistsPred82 d,
        SchemesCurvesNs430.schemes_curves_eq_lem_10 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d)]
      exact (Category.comp_id _).trans (SchemesCurvesNs430.schemes_curves_eq_lem_10 d).symm
  | succ m ih =>
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (m + 1),
        SchemesCurvesNs430.schemes_curves_eq_lem_2086 Z IsConvexMeasureExistsPred82 d m, ih]
      exact (SchemesCurvesNs430.schemes_curves_eq_lem_1588 d m).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_324 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 0 = 𝟙 Y :=
  (SchemesCurvesNs430.abs_eq_lem_860 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0).trans
    ((SchemesCurvesNs430.schemes_curves_eq_lem_10 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d)).trans rfl)

private theorem schemes_curves_eq_of_ideal_scheme_lem_786 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (n : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (n + 1) = d.schemesCurvesDef_28.schemesCurvesDef_52 n :=
  (SchemesCurvesNs430.abs_eq_lem_860 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (n + 1)).trans
    ((schemes_curves_eq_of_ideal_scheme_lem_610 Z IsConvexMeasureExistsPred82 d n).trans (SchemesCurvesNs430.abs_eq_lem_860 d n).symm)

private theorem schemes_curves_eq_of_scheme_lem_886 {A B : Scheme.{u}} (f : A ⟶ B) (h1 : A = A)
    (h2 : B = B) : eqToHom h1 ≫ f ≫ eqToHom h2 = f := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem schemes_curves_eq_of_ideal_lem_202 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' 0 hj = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem schemes_curves_eq_of_ideal_lem_476 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (h : n + 1 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length)
    (hn : n ≤ d'.schemesCurvesDef_28.length) :
    IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' (n + 1) h = c.map n hn := by
  show eqToHom (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n) ≫
      c.map n (schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n h) ≫
      eqToHom (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx n)).symm = c.map n hn
  exact schemes_curves_eq_of_scheme_lem_886 (c.map n hn) (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n)
    (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx n)).symm

private theorem schemes_curves_prop_of_ideal_lem_176 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ))
    (hj : 0 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    IsPullback (IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' 0 hj)
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_52 0)
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (absDef_290 c.idx 0)) φ := by
  have key : IsPullback φ (𝟙 X') (𝟙 X) φ := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  have h1 : IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' 0 hj = φ := schemes_curves_eq_of_ideal_lem_202 c Z IsConvexMeasureExistsPred82 hZ' hj
  have h2 : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_52 0 = 𝟙 X' :=
    schemes_curves_eq_of_ideal_scheme_lem_324 (Z.comap φ) hZ' d'
  have h3 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (absDef_290 c.idx 0) = 𝟙 X :=
    schemes_curves_eq_of_ideal_scheme_lem_324 Z IsConvexMeasureExistsPred82 d
  rw [h1, h2, h3]
  exact key

private theorem schemes_curves_prop_of_ideal_lem_152 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (n : ℕ)
    (hj : n + 1 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    IsPullback (IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' (n + 1) hj)
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_52 (n + 1))
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (absDef_290 c.idx (n + 1))) φ := by
  have h1 : IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' (n + 1) hj =
      c.map n (schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n hj) :=
    schemes_curves_eq_of_ideal_lem_476 c Z IsConvexMeasureExistsPred82 hZ' n hj (schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n hj)
  have h2 : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_52 (n + 1) =
      d'.schemesCurvesDef_28.schemesCurvesDef_52 n := schemes_curves_eq_of_ideal_scheme_lem_786 (Z.comap φ) hZ' d' n
  have h3 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (absDef_290 c.idx (n + 1)) =
      d.schemesCurvesDef_28.schemesCurvesDef_52 (c.idx n) := schemes_curves_eq_of_ideal_scheme_lem_786 Z IsConvexMeasureExistsPred82 d (c.idx n)
  rw [h1, h2, h3]
  exact c.isPullback n (schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n hj)

private theorem schemes_curves_prop_of_ideal_lem_282 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    IsPullback (IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' j hj)
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_52 j)
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (absDef_290 c.idx j)) φ := by
  cases j with
  | zero => exact schemes_curves_prop_of_ideal_lem_176 c Z IsConvexMeasureExistsPred82 hZ' _
  | succ n => exact schemes_curves_prop_of_ideal_lem_152 c Z IsConvexMeasureExistsPred82 hZ' n _

private theorem schemes_curves_eq_of_scheme_lem_482 {A' B' A B Y' Y V' V : Scheme.{u}}
    (h_step_hyp_14926 : A' = Y') (h_step_hyp_50370 : B' = V') (e0 : A = Y) (e1 : B = V)
    {s' : V' ⟶ Y'} {ψ : Y' ⟶ Y} {m : V' ⟶ V} {s : V ⟶ Y}
    (hw : m ≫ s = s' ≫ ψ)
    {L1 : B' ⟶ A'} {L2 : A' ⟶ A} {ArtinGaloisNs1956 : B' ⟶ B} {ArtinGaloisNs2232 : B ⟶ A}
    (val_fld_5668 : HEq L1 s') (hL2 : HEq L2 ψ) (hR1 : HEq ArtinGaloisNs1956 m) (h_le_hyp_668 : HEq ArtinGaloisNs2232 s) :
    L1 ≫ L2 = ArtinGaloisNs1956 ≫ ArtinGaloisNs2232 := by
  subst h_step_hyp_14926
  subst h_step_hyp_50370
  subst e0
  subst e1
  have h1 : L1 = s' := eq_of_heq val_fld_5668
  have h2 : L2 = ψ := eq_of_heq hL2
  have h3 : ArtinGaloisNs1956 = m := eq_of_heq hR1
  have h4 : ArtinGaloisNs2232 = s := eq_of_heq h_le_hyp_668
  rw [h1, h2, h3, h4, hw]

private theorem schemes_curves_eq_of_ideal_scheme_lem_620 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (n : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_78 (n + 1) = d.schemesCurvesDef_28.schemesCurvesDef_78 n := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_2086]

private theorem schemes_curves_eq_of_ideal_scheme_lem_214 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_78 0 = d.schemesCurvesDef_28.schemesCurvesDef_52 0 := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_4080, SchemesCurvesNs174.schemes_curves_eq_lem_120,
    SchemesCurvesNs430.schemes_curves_eq_lem_2642]

private theorem schemes_curves_eq_of_ideal_scheme_lem_918 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (m : ℕ) (h : 0 ≤ m) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem h =
      (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 m := by
  rw [SchemesCurvesNs174.schemes_curves_eq_lem_2214, SchemesCurvesNs430.schemes_curves_eq_lem_2642, SchemesCurvesNs430.schemes_curves_eq_lem_3612,
    Iso.refl_hom]
  exact (Category.comp_id _).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_8 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (n : ℕ) (h : n + 1 ≤ n + 1 + 1)
    (h' : n ≤ n + 1) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem h = d.schemesCurvesDef_28.ideal_prime_eq_zero_lem h' :=
  ((SchemesCurvesNs174.schemes_curves_eq_lem_2434 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 (n + 1)).symm.trans
      (schemes_curves_eq_of_ideal_scheme_lem_620 Z IsConvexMeasureExistsPred82 d n)).trans
    (SchemesCurvesNs174.schemes_curves_eq_lem_2434 d.schemesCurvesDef_28 n)

private theorem schemes_curves_eq_of_ideal_scheme_lem_362 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) {a b : ℕ} (hab : a ≤ b)
    (h : a + 1 ≤ b + 1) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem h = d.schemesCurvesDef_28.ideal_prime_eq_zero_lem hab := by
  revert h
  induction b, hab using Nat.le_induction with
  | base =>
      intro h
      exact (SchemesCurvesNs174.schemes_curves_eq_lem_2952 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 h).trans
        (SchemesCurvesNs174.schemes_curves_eq_lem_2952 d.schemesCurvesDef_28 (le_refl a)).symm
  | succ m hm ih =>
      intro h
      have e1 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.add_le_add_right hm 1) =
          d.schemesCurvesDef_28.ideal_prime_eq_zero_lem hm := ih (Nat.add_le_add_right hm 1)
      have e2 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ (m + 1)) =
          d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ m) :=
        schemes_curves_eq_of_ideal_scheme_lem_8 Z IsConvexMeasureExistsPred82 d m (Nat.le_succ (m + 1)) (Nat.le_succ m)
      have matrix_linear_eq_lem_9940 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem h =
          (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.le_succ (m + 1)) ≫
            (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem (Nat.add_le_add_right hm 1) :=
        (SchemesCurvesNs174.schemes_curves_eq_lem_2442 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28
          (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1))).symm
      rw [matrix_linear_eq_lem_9940, e1, e2]
      exact SchemesCurvesNs174.schemes_curves_eq_lem_2442 d.schemesCurvesDef_28 hm (Nat.le_succ m)

private theorem schemes_curves_eq_of_ideal_lem_156 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.schemesCurvesDef_78 j ≫
        IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' j (le_of_lt hj) =
      IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' (j + 1) hj ≫
        (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem
          (le_of_lt (schemes_curves_lt_of_ideal_lem_10 c Z IsConvexMeasureExistsPred82 hZ' j hj)) := by
  cases j with
  | zero =>
      have hlen : 0 ≤ d'.schemesCurvesDef_28.length := Nat.zero_le _
      refine schemes_curves_eq_of_scheme_lem_482 (schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d')
        (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' 0)
        (schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d)
        (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx 0))
        ((c.isPullback 0 hlen).w) ?_ ?_ ?_ ?_
      · exact heq_of_eq (schemes_curves_eq_of_ideal_scheme_lem_214 (Z.comap φ) hZ' d')
      · exact heq_of_eq (schemes_curves_eq_of_ideal_lem_202 c Z IsConvexMeasureExistsPred82 hZ' (le_of_lt hj))
      · exact heq_of_eq (schemes_curves_eq_of_ideal_lem_476 c Z IsConvexMeasureExistsPred82 hZ' 0 hj hlen)
      · exact heq_of_eq ((schemes_curves_eq_of_ideal_scheme_lem_918 Z IsConvexMeasureExistsPred82 d (c.idx 0 + 1) (Nat.zero_le _)).trans
          (schemes_curves_eq_of_ideal_scheme_lem_786 Z IsConvexMeasureExistsPred82 d (c.idx 0)))
  | succ n =>
      have hn : n < d'.schemesCurvesDef_28.length := by
        have hlen := schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
        omega
      refine schemes_curves_eq_of_scheme_lem_482 (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n)
        (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' (n + 1))
        (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx n))
        (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx (n + 1)))
        ((c.step n hn).symm) ?_ ?_ ?_ ?_
      · exact heq_of_eq (schemes_curves_eq_of_ideal_scheme_lem_620 (Z.comap φ) hZ' d' n)
      · exact heq_of_eq (schemes_curves_eq_of_ideal_lem_476 c Z IsConvexMeasureExistsPred82 hZ' n (le_of_lt hj) (le_of_lt hn))
      · exact heq_of_eq (schemes_curves_eq_of_ideal_lem_476 c Z IsConvexMeasureExistsPred82 hZ' (n + 1) hj hn)
      · exact heq_of_eq (schemes_curves_eq_of_ideal_scheme_lem_362 Z IsConvexMeasureExistsPred82 d (le_of_lt (c.prop_fld_1242 n hn))
          (Nat.add_le_add_right (le_of_lt (c.prop_fld_1242 n hn)) 1))

private theorem schemes_curves_eq_of_ideal_scheme_lem_262 {A A' B B' : Scheme.{u}} (hA : A' = A) (hB : B = B')
    (g : A ⟶ B) (J : B.IdealSheafData) (K : A.IdealSheafData) (hK : K = J.comap g)
    (J' : A'.IdealSheafData) (IsAnalyticDetDerivLePred : B'.IdealSheafData)
    (h_eq_hyp_5164 : HEq IsAnalyticDetDerivLePred J) (hJ' : HEq J' K) :
    J' = IsAnalyticDetDerivLePred.comap (eqToHom hA ≫ g ≫ eqToHom hB) := by
  subst hA
  subst hB
  have e1 : IsAnalyticDetDerivLePred = J := eq_of_heq h_eq_hyp_5164
  have e2 : J' = K := eq_of_heq hJ'
  rw [e1, e2, hK]
  simp

private theorem schemes_curves_eq_of_ideal_lem_154 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (j : ℕ)
    (hj : j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center j =
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (absDef_290 c.idx j)).comap
        (IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ' j (le_of_lt hj)) := by
  cases j with
  | zero =>
      refine schemes_curves_eq_of_ideal_scheme_lem_262 (schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d')
        (schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d).symm φ Z (Z.comap φ) rfl
        ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center 0)
        ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center 0) ?_ ?_
      · exact heq_of_eq ((SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0).trans
          (SchemesCurvesNs430.schemes_curves_eq_lem_108 Z IsConvexMeasureExistsPred82 d))
      · exact heq_of_eq
          ((SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d') 0).trans
            (SchemesCurvesNs430.schemes_curves_eq_lem_108 (Z.comap φ) hZ' d'))
  | succ n =>
      have hlen : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length
          = d'.schemesCurvesDef_28.length + 1 := schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
      have hn' : n < d'.schemesCurvesDef_28.length := by omega
      refine schemes_curves_eq_of_ideal_scheme_lem_262 (schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n)
        (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx n)).symm (c.map n (le_of_lt hn'))
        (d.schemesCurvesDef_28.center (c.idx n)) (d'.schemesCurvesDef_28.center n) (c.prop_fld_154 n hn')
        ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center (n + 1))
        ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (c.idx n + 1)) ?_ ?_
      · exact heq_of_eq
          ((SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (c.idx n + 1)).trans
            ((SchemesCurvesNs430.scheme_eq_lem_2 Z IsConvexMeasureExistsPred82 d (c.idx n)).trans
              (SchemesCurvesNs430.schemes_curves_eq_lem_1950 d (c.idx n)).symm))
      · exact heq_of_eq
          ((SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d') (n + 1)).trans
            ((SchemesCurvesNs430.scheme_eq_lem_2 (Z.comap φ) hZ' d' n).trans
              (SchemesCurvesNs430.schemes_curves_eq_lem_1950 d' n).symm))

private theorem schemes_curves_ne_of_ideal_lem_2 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (h_ne_hyp_400 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (coeff_ne_zero_of_val_lem : Z.comap φ ≠ ⊤) (j : ℕ)
    (hj : j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center j ≠ ⊤ := by
  have hlen : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length = d'.schemesCurvesDef_28.length + 1 :=
    schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
  cases j with
  | zero =>
      have h0 : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center 0 = Z.comap φ :=
        (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d') 0).trans
          (SchemesCurvesNs430.schemes_curves_eq_lem_108 (Z.comap φ) hZ' d')
      intro htop
      exact coeff_ne_zero_of_val_lem (h0.symm.trans htop)
  | succ n =>
      have hn : n < d'.schemesCurvesDef_28.length := by omega
      have h1 : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center (n + 1) =
          d'.schemesCurvesDef_28.center n :=
        (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d') (n + 1)).trans
          ((SchemesCurvesNs430.scheme_eq_lem_2 (Z.comap φ) hZ' d' n).trans
            (SchemesCurvesNs430.schemes_curves_eq_lem_1950 d' n).symm)
      intro htop
      exact c.schemes_curves_ne_of_scheme_lem_2 n hn (h1.symm.trans htop)

private theorem schemes_curves_eq_of_ideal_scheme_lem_752 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) (n : ℕ) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (n + 1) = d.schemesCurvesDef_28.center n :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (n + 1)).trans
    ((SchemesCurvesNs430.scheme_eq_lem_2 Z IsConvexMeasureExistsPred82 d n).trans (SchemesCurvesNs430.schemes_curves_eq_lem_1950 d n).symm)

private theorem schemes_curves_prop_of_ideal_lem_158 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (i : ℕ)
    (hi : i < (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length)
    (h_step_hyp_49642 : ∀ j : ℕ, j < (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length →
      absDef_290 c.idx j ≠ i)
    (z : ↥((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 i))
    (hz : z ∈ ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  have hlen' : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length = d'.schemesCurvesDef_28.length + 1 :=
    schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
  have hlen : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length = d.schemesCurvesDef_28.length + 1 :=
    schemes_curves_eq_of_ideal_lem_190 Z IsConvexMeasureExistsPred82 d
  have h0 : absDef_290 c.idx 0 ≠ i := h_step_hyp_49642 0 (by omega)
  rw [schemes_curves_eq_zero_lem_118] at h0
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : n < d.schemesCurvesDef_28.length := by omega
  have h_step_hyp_13084 : ∀ m : ℕ, m < d'.schemesCurvesDef_28.length → c.idx m ≠ n := by
    intro m hm hmn
    exact h_step_hyp_49642 (m + 1) (by omega) (by rw [schemes_curves_eq_lem_570, hmn])
  have deriv_card_coeff_prop_lem : z ∈ (d.schemesCurvesDef_28.center n).support := by
    have hz2 := hz
    rw [schemes_curves_eq_of_ideal_scheme_lem_752 Z IsConvexMeasureExistsPred82 d n] at hz2
    exact hz2
  intro heq
  refine c.omitted n hn h_step_hyp_13084 z deriv_card_coeff_prop_lem x' ?_
  rw [← schemes_curves_eq_of_ideal_scheme_lem_786 Z IsConvexMeasureExistsPred82 d n]
  exact heq

def idealSchemeDef_78 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (coeff_ne_zero_of_val_lem : Z.comap φ ≠ ⊤) :
    SchemesCurvesNs654 φ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28
      (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 where
  idx := absDef_290 c.idx
  map := IsAbsIdealLePred c Z IsConvexMeasureExistsPred82 hZ'
  val_fld_276 := schemes_curves_eq_of_ideal_lem_252 c Z IsConvexMeasureExistsPred82 hZ'
  prop_fld_948 := schemes_curves_lt_of_ideal_lem_20 c Z IsConvexMeasureExistsPred82 hZ'
  prop_fld_1242 := schemes_curves_lt_of_ideal_lem_10 c Z IsConvexMeasureExistsPred82 hZ'
  isPullback := schemes_curves_prop_of_ideal_lem_282 c Z IsConvexMeasureExistsPred82 hZ'
  step := schemes_curves_eq_of_ideal_lem_156 c Z IsConvexMeasureExistsPred82 hZ'
  prop_fld_154 := schemes_curves_eq_of_ideal_lem_154 c Z IsConvexMeasureExistsPred82 hZ'
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_ideal_lem_2 c Z IsConvexMeasureExistsPred82 hZ' coeff_ne_zero_of_val_lem
  omitted := schemes_curves_prop_of_ideal_lem_158 c Z IsConvexMeasureExistsPred82 hZ'

private def idealDef_116 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.schemesCurvesDef_28.length) :
    d'.schemesCurvesDef_28.IsAbsEqPred4 j ⟶ (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 (IsSchemesCurvesNePred2 c.idx j) :=
  c.map j hj ≫ eqToHom (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx j)).symm

private theorem schemes_curves_eq_of_ideal_lem_358 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) :
    IsSchemesCurvesNePred2 c.idx d'.schemesCurvesDef_28.length = (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length := by
  rw [ideal_eq_lem_48, schemes_curves_eq_of_ideal_lem_190, c.val_fld_276]

private theorem schemes_curves_lt_of_ideal_lem {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j < d'.schemesCurvesDef_28.length) :
    IsSchemesCurvesNePred2 c.idx j < (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length := by
  have hlen : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length = d.schemesCurvesDef_28.length + 1 :=
    schemes_curves_eq_of_ideal_lem_190 Z IsConvexMeasureExistsPred82 d
  have hc : c.idx j < d.schemesCurvesDef_28.length := c.prop_fld_948 j hj
  rw [hlen, ideal_eq_lem_48]
  omega

private theorem schemes_curves_lt_of_ideal_lem_18 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (h_ne_hyp_400 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j < d'.schemesCurvesDef_28.length) :
    IsSchemesCurvesNePred2 c.idx j < IsSchemesCurvesNePred2 c.idx (j + 1) := by
  have h : c.idx j < c.idx (j + 1) := c.prop_fld_1242 j hj
  simp only [ideal_eq_lem_48]
  omega

private theorem schemes_curves_prop_of_ideal_lem_84 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.schemesCurvesDef_28.length) :
    IsPullback (idealDef_116 c Z IsConvexMeasureExistsPred82 j hj) (d'.schemesCurvesDef_28.schemesCurvesDef_52 j)
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (IsSchemesCurvesNePred2 c.idx j)) φ := by
  have h1 : idealDef_116 c Z IsConvexMeasureExistsPred82 j hj = c.map j hj := by
    show c.map j hj ≫ 𝟙 (d.schemesCurvesDef_28.IsAbsEqPred4 (c.idx j)) = c.map j hj
    simp
  have h2 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 (IsSchemesCurvesNePred2 c.idx j) =
      d.schemesCurvesDef_28.schemesCurvesDef_52 (c.idx j) := schemes_curves_eq_of_ideal_scheme_lem_786 Z IsConvexMeasureExistsPred82 d (c.idx j)
  rw [h1, h2]
  exact c.isPullback j hj

private theorem schemes_curves_eq_of_scheme_lem_518 {A B : Scheme.{u}} (f : A ⟶ B) (h : B = B) :
    f ≫ eqToHom h = f := by
  rw [eqToHom_refl, Category.comp_id]

private theorem schemes_curves_eq_of_ideal_lem {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j ≤ d'.schemesCurvesDef_28.length) :
    idealDef_116 c Z IsConvexMeasureExistsPred82 j hj = c.map j hj :=
  schemes_curves_eq_of_scheme_lem_518 (c.map j hj) (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx j)).symm

private theorem schemes_curves_eq_of_ideal_lem_276 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j < d'.schemesCurvesDef_28.length) :
    d'.schemesCurvesDef_28.schemesCurvesDef_78 j ≫ idealDef_116 c Z IsConvexMeasureExistsPred82 j (le_of_lt hj) =
      idealDef_116 c Z IsConvexMeasureExistsPred82 (j + 1) hj ≫
        (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem
          (le_of_lt (schemes_curves_lt_of_ideal_lem_18 c Z IsConvexMeasureExistsPred82 j hj)) := by
  have h1 : idealDef_116 c Z IsConvexMeasureExistsPred82 j (le_of_lt hj) = c.map j (le_of_lt hj) :=
    schemes_curves_eq_of_ideal_lem c Z IsConvexMeasureExistsPred82 j (le_of_lt hj)
  have h2 : idealDef_116 c Z IsConvexMeasureExistsPred82 (j + 1) hj = c.map (j + 1) hj :=
    schemes_curves_eq_of_ideal_lem c Z IsConvexMeasureExistsPred82 (j + 1) hj
  have h_step_hyp_8128 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.ideal_prime_eq_zero_lem
        (le_of_lt (schemes_curves_lt_of_ideal_lem_18 c Z IsConvexMeasureExistsPred82 j hj)) =
      d.schemesCurvesDef_28.ideal_prime_eq_zero_lem (le_of_lt (c.prop_fld_1242 j hj)) :=
    schemes_curves_eq_of_ideal_scheme_lem_362 Z IsConvexMeasureExistsPred82 d (le_of_lt (c.prop_fld_1242 j hj))
      (le_of_lt (schemes_curves_lt_of_ideal_lem_18 c Z IsConvexMeasureExistsPred82 j hj))
  rw [h1, h2, h_step_hyp_8128]
  exact c.step j hj

private theorem schemes_curves_eq_of_ideal_scheme_lem_412 {A B B' : Scheme.{u}} (hB : B = B') (g : A ⟶ B)
    (J : B.IdealSheafData) (J' : B'.IdealSheafData) (K : A.IdealSheafData)
    (hK : K = J.comap g) (matrix_eq_zero_lem_168 : HEq J' J) :
    K = J'.comap (g ≫ eqToHom hB) := by
  subst hB
  have h1 : J' = J := eq_of_heq matrix_eq_zero_lem_168
  subst h1
  rw [hK]
  simp

private theorem schemes_curves_eq_of_ideal_lem_436 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (j : ℕ) (hj : j < d'.schemesCurvesDef_28.length) :
    d'.schemesCurvesDef_28.center j =
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (IsSchemesCurvesNePred2 c.idx j)).comap
        (idealDef_116 c Z IsConvexMeasureExistsPred82 j (le_of_lt hj)) := by
  have hc : d'.schemesCurvesDef_28.center j =
      (d.schemesCurvesDef_28.center (c.idx j)).comap (c.map j (le_of_lt hj)) := c.prop_fld_154 j hj
  have matrix_eq_zero_lem_168 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (c.idx j + 1) =
      d.schemesCurvesDef_28.center (c.idx j) :=
    (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) (c.idx j + 1)).trans
      ((SchemesCurvesNs430.scheme_eq_lem_2 Z IsConvexMeasureExistsPred82 d (c.idx j)).trans
        (SchemesCurvesNs430.schemes_curves_eq_lem_1950 d (c.idx j)).symm)
  show d'.schemesCurvesDef_28.center j =
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (c.idx j + 1)).comap
        (c.map j (le_of_lt hj) ≫ eqToHom (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx j)).symm)
  exact schemes_curves_eq_of_ideal_scheme_lem_412 (schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d (c.idx j)).symm
    (c.map j (le_of_lt hj)) (d.schemesCurvesDef_28.center (c.idx j))
    ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (c.idx j + 1))
    (d'.schemesCurvesDef_28.center j) hc (heq_of_eq matrix_eq_zero_lem_168)

private theorem schemes_curves_ne_of_ideal_lem_6 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (_Z : X.IdealSheafData)
    (h_ne_hyp_400 : SchemesCurvesNs742 (𝟙 X) _Z) (j : ℕ) (hj : j < d'.schemesCurvesDef_28.length) :
    d'.schemesCurvesDef_28.center j ≠ ⊤ := c.schemes_curves_ne_of_scheme_lem_2 j hj

private theorem schemes_curves_ne_of_ideal_supp_lem {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (htop : Z.comap φ = ⊤) (i : ℕ)
    (hi : i < (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length)
    (h_step_hyp_49642 : ∀ j : ℕ, j < d'.schemesCurvesDef_28.length → IsSchemesCurvesNePred2 c.idx j ≠ i)
    (z : ↥((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 i))
    (hz : z ∈ ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center i).support) (x' : ↥X') :
    φ.base x' ≠ ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 i).base z := by
  have hlen : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.length = d.schemesCurvesDef_28.length + 1 :=
    schemes_curves_eq_of_ideal_lem_190 Z IsConvexMeasureExistsPred82 d
  cases i with
  | zero =>
      intro heq
      have hc0 : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center 0 = Z :=
        (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0).trans
          (SchemesCurvesNs430.schemes_curves_eq_lem_108 Z IsConvexMeasureExistsPred82 d)
      have h_eq_hyp_194 : z ∈ Z.support := by
        rw [hc0] at hz
        exact hz
      have hst : (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_52 0 = 𝟙 X :=
        schemes_curves_eq_of_ideal_scheme_lem_324 Z IsConvexMeasureExistsPred82 d
      have hb : φ.base x' ∈ Z.support := by
        rw [heq, hst]
        exact h_eq_hyp_194
      have hmem : x' ∈ (Z.comap φ).support :=
        AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hb
      exact AlgebraicGeometry.Scheme.IdealSheafData.supp_ne_of_ideal_lem
        (Z.comap φ) x' hmem htop
  | succ n =>
      have hn : n < d.schemesCurvesDef_28.length := by omega
      have h_step_hyp_13084 : ∀ m : ℕ, m < d'.schemesCurvesDef_28.length → c.idx m ≠ n := by
        intro m hm hmn
        exact h_step_hyp_49642 m hm (by rw [ideal_eq_lem_48, hmn])
      have deriv_card_coeff_prop_lem : z ∈ (d.schemesCurvesDef_28.center n).support := by
        have hz2 := hz
        rw [schemes_curves_eq_of_ideal_scheme_lem_752 Z IsConvexMeasureExistsPred82 d n] at hz2
        exact hz2
      intro heq
      refine c.omitted n hn h_step_hyp_13084 z deriv_card_coeff_prop_lem x' ?_
      rw [← schemes_curves_eq_of_ideal_scheme_lem_786 Z IsConvexMeasureExistsPred82 d n]
      exact heq

def idealDef_88 {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'} {d : SchemesCurvesNs430 X}
    (c : SchemesCurvesNs654 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    SchemesCurvesNs654 φ d'.schemesCurvesDef_28 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 where
  idx := IsSchemesCurvesNePred2 c.idx
  map := idealDef_116 c Z IsConvexMeasureExistsPred82
  val_fld_276 := schemes_curves_eq_of_ideal_lem_358 c Z IsConvexMeasureExistsPred82
  prop_fld_948 := schemes_curves_lt_of_ideal_lem c Z IsConvexMeasureExistsPred82
  prop_fld_1242 := schemes_curves_lt_of_ideal_lem_18 c Z IsConvexMeasureExistsPred82
  isPullback := schemes_curves_prop_of_ideal_lem_84 c Z IsConvexMeasureExistsPred82
  step := schemes_curves_eq_of_ideal_lem_276 c Z IsConvexMeasureExistsPred82
  prop_fld_154 := schemes_curves_eq_of_ideal_lem_436 c Z IsConvexMeasureExistsPred82
  schemes_curves_ne_of_scheme_lem_2 := schemes_curves_ne_of_ideal_lem_6 c Z IsConvexMeasureExistsPred82
  omitted := schemes_curves_ne_of_ideal_supp_lem c Z IsConvexMeasureExistsPred82 htop

end SchemesCurvesNs654

theorem SchemesCurvesNs566.idealSchemeDef_78 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (h : SchemesCurvesNs566 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) (coeff_ne_zero_of_val_lem : Z.comap φ ≠ ⊤) :
    SchemesCurvesNs566 φ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28
      (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 := by
  obtain ⟨c⟩ := h.schemes_curves_nonempty_of_scheme_lem_2
  exact (c.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 hZ' coeff_ne_zero_of_val_lem).schemes_curves_prop_lem_64

theorem SchemesCurvesNs566.idealDef_88 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (h : SchemesCurvesNs566 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (htop : Z.comap φ = ⊤) :
    SchemesCurvesNs566 φ d'.schemesCurvesDef_28 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 := by
  obtain ⟨c⟩ := h.schemes_curves_nonempty_of_scheme_lem_2
  exact (c.idealDef_88 Z IsConvexMeasureExistsPred82 htop).schemes_curves_prop_lem_64

private def IsAbsIdealSchemeLePred {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.schemesCurvesDef_28.length → (d'.schemesCurvesDef_28.IsAbsEqPred4 i ⟶ d.schemesCurvesDef_28.IsAbsEqPred4 i)) :
    ∀ i : ℕ, i ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length →
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.IsAbsEqPred4 i ⟶
        (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.IsAbsEqPred4 i)
  | 0, _ =>
      eqToHom (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d') ≫ φ ≫
        eqToHom (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d).symm
  | (n + 1), h =>
      eqToHom (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n) ≫
        σ n (SchemesCurvesNs654.schemes_curves_le_of_ideal_lem_96 (Z.comap φ) hZ' d' n h) ≫
        eqToHom (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d n).symm

private theorem schemes_curves_eq_of_ideal_scheme_lem_1148 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.schemesCurvesDef_28.length → (d'.schemesCurvesDef_28.IsAbsEqPred4 i ⟶ d.schemesCurvesDef_28.IsAbsEqPred4 i))
    (h : 0 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length) :
    IsAbsIdealSchemeLePred φ Z IsConvexMeasureExistsPred82 hZ' σ 0 h = φ := by
  show 𝟙 X' ≫ φ ≫ 𝟙 X = φ
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_442 {X X' : Scheme.{u}} (φ : X' ⟶ X) {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ))
    (σ : ∀ i : ℕ, i ≤ d'.schemesCurvesDef_28.length → (d'.schemesCurvesDef_28.IsAbsEqPred4 i ⟶ d.schemesCurvesDef_28.IsAbsEqPred4 i)) (n : ℕ)
    (h : n + 1 ≤ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length)
    (hn : n ≤ d'.schemesCurvesDef_28.length) :
    IsAbsIdealSchemeLePred φ Z IsConvexMeasureExistsPred82 hZ' σ (n + 1) h = σ n hn := by
  show 𝟙 (d'.schemesCurvesDef_28.IsAbsEqPred4 n) ≫ σ n hn ≫ 𝟙 (d.schemesCurvesDef_28.IsAbsEqPred4 n) = σ n hn
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_470 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.isoZero.hom = 𝟙 Y := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_2642, SchemesCurvesNs430.schemes_curves_eq_lem_3612, Iso.refl_hom]

private theorem schemes_curves_eq_of_scheme_lem_74 {A B P Q : Scheme.{u}} (coreArithmeticDef_660 : P = A) (coreArithmeticDef_482 : Q = B)
    (ψ : A ⟶ B) (I : Q ⟶ B) (J : P ⟶ A) (hI : HEq I (𝟙 B)) (matrix_eq_zero_lem_168 : HEq J (𝟙 A)) :
    (eqToHom coreArithmeticDef_660 ≫ ψ ≫ eqToHom coreArithmeticDef_482.symm) ≫ I = J ≫ ψ := by
  subst coreArithmeticDef_660
  subst coreArithmeticDef_482
  have h1 := eq_of_heq hI
  have h2 := eq_of_heq matrix_eq_zero_lem_168
  rw [h1, h2]
  simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_320 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.schemesCurvesDef_78 0 = d.schemesCurvesDef_28.isoZero.hom := by
  rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_4080, SchemesCurvesNs430.schemes_curves_eq_lem_2642]

private theorem schemes_curves_eq_lem_108 {Y : Scheme.{u}} (Z : Y.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 Y) Z) (d : SchemesCurvesNs430 Y) :
    (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center 0 = Z :=
  (SchemesCurvesNs430.schemes_curves_eq_lem_1950 (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d) 0).trans
    (SchemesCurvesNs430.schemes_curves_eq_lem_108 Z IsConvexMeasureExistsPred82 d)

private theorem schemes_curves_prop_of_scheme_lem_48 {P Q R S : Scheme.{u}} {f f' : P ⟶ Q} {g g' : P ⟶ R}
    {h h' : Q ⟶ S} {k k' : R ⟶ S} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f' g' h' k') : IsPullback f g h k := by
  rw [hf, hg, hh, hk]
  exact H

theorem SchemesCurvesNs138.idealSchemeDef_78 {X X' : Scheme.{u}} {φ : X' ⟶ X} {d' : SchemesCurvesNs430 X'}
    {d : SchemesCurvesNs430 X} (h : SchemesCurvesNs138 φ d'.schemesCurvesDef_28 d.schemesCurvesDef_28) (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (hZ' : SchemesCurvesNs742 (𝟙 X') (Z.comap φ)) :
    SchemesCurvesNs138 φ (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28
      (SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28 := by
  obtain ⟨hlen, σ, h0, hpb, prop_fld_860⟩ := h
  refine ⟨?_, IsAbsIdealSchemeLePred φ Z IsConvexMeasureExistsPred82 hZ' σ, ?_, ?_, ?_⟩
  · rw [SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d',
      SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_190 Z IsConvexMeasureExistsPred82 d, hlen]
  · exact schemes_curves_eq_of_scheme_lem_74
      (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d')
      (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d) φ
      ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.isoZero.hom)
      ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.isoZero.hom)
      (heq_of_eq (schemes_curves_eq_of_ideal_scheme_lem_470 Z IsConvexMeasureExistsPred82 d))
      (heq_of_eq (schemes_curves_eq_of_ideal_scheme_lem_470 (Z.comap φ) hZ' d'))
  · intro i hi
    cases i with
    | zero =>
        have hz : (0 : ℕ) ≤ d'.schemesCurvesDef_28.length := Nat.zero_le _
        have hsq : IsPullback (σ 0 hz) d'.schemesCurvesDef_28.isoZero.hom d.schemesCurvesDef_28.isoZero.hom φ :=
          (IsPullback.of_horiz_isIso ⟨h0.symm⟩).flip
        exact schemes_curves_prop_of_scheme_lem_48 (schemes_curves_eq_of_ideal_scheme_lem_442 φ Z IsConvexMeasureExistsPred82 hZ' σ 0 hi hz)
          (schemes_curves_eq_of_ideal_scheme_lem_320 (Z.comap φ) hZ' d') (schemes_curves_eq_of_ideal_scheme_lem_320 Z IsConvexMeasureExistsPred82 d)
          (schemes_curves_eq_of_ideal_scheme_lem_1148 φ Z IsConvexMeasureExistsPred82 hZ' σ hi.le) hsq
    | succ n =>
        have hlen' : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length
            = d'.schemesCurvesDef_28.length + 1 := SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
        have hn : n < d'.schemesCurvesDef_28.length := by omega
        exact schemes_curves_prop_of_scheme_lem_48 (schemes_curves_eq_of_ideal_scheme_lem_442 φ Z IsConvexMeasureExistsPred82 hZ' σ (n + 1) hi hn)
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_620 (Z.comap φ) hZ' d' n)
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_620 Z IsConvexMeasureExistsPred82 d n)
          (schemes_curves_eq_of_ideal_scheme_lem_442 φ Z IsConvexMeasureExistsPred82 hZ' σ n hi.le hn.le) (hpb n hn)
  · intro i hi
    cases i with
    | zero =>
        exact SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_262
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 (Z.comap φ) hZ' d')
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_234 Z IsConvexMeasureExistsPred82 d).symm φ Z (Z.comap φ) rfl
          ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center 0)
          ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center 0)
          (heq_of_eq (schemes_curves_eq_lem_108 Z IsConvexMeasureExistsPred82 d))
          (heq_of_eq (schemes_curves_eq_lem_108 (Z.comap φ) hZ' d'))
    | succ n =>
        have hlen' : (SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.length
            = d'.schemesCurvesDef_28.length + 1 := SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_190 (Z.comap φ) hZ' d'
        have hn : n < d'.schemesCurvesDef_28.length := by omega
        exact SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_262
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_288 (Z.comap φ) hZ' d' n)
          (SchemesCurvesNs654.schemes_curves_eq_of_ideal_lem_288 Z IsConvexMeasureExistsPred82 d n).symm (σ n hn.le)
          (d.schemesCurvesDef_28.center n) (d'.schemesCurvesDef_28.center n) (prop_fld_860 n hn)
          ((SchemesCurvesNs430.idealSchemeDef_78 (Z.comap φ) hZ' d').schemesCurvesDef_28.center (n + 1))
          ((SchemesCurvesNs430.idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).schemesCurvesDef_28.center (n + 1))
          (heq_of_eq (SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_752 Z IsConvexMeasureExistsPred82 d n))
          (heq_of_eq (SchemesCurvesNs654.schemes_curves_eq_of_ideal_scheme_lem_752 (Z.comap φ) hZ' d' n))

end SchemesCurvesNs936

end
