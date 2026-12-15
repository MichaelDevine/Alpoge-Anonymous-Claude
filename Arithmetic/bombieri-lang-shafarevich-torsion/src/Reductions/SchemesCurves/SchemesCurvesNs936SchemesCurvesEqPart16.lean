import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme112
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936DataSchemesCurvesNs506
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_106 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    idealIdealSchemeDef_4 f Z ⊤ = ⊤ := by
  have h := schemes_curves_le_of_ideal_scheme_lem_156 f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ idealIdealSchemeDef_4 f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_184 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (i : ℕ) :
    d.convex_measure_le_lem_14 i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216]
      simp
  | succ i ih =>
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_540, ih, schemes_curves_eq_of_ideal_scheme_lem_106]

structure SchemesCurvesNs430.SchemesCurvesNs234 {X : Scheme.{u}} (s₁ s₂ : SchemesCurvesNs430 X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  prop_fld_2178 : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  prop_fld_1066 : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  prop_fld_102 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def SchemesCurvesNs430.SchemesCurvesNs234.schemeDef {X : Scheme.{u}} {s₁ s₂ : SchemesCurvesNs430 X} (e : s₁.SchemesCurvesNs234 s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem schemes_curves_eq_of_scheme_lem_226 {X : Scheme.{u}} (s : SchemesCurvesNs430 X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def SchemesCurvesNs430.schemeDef_186 {X : Scheme.{u}} (s : SchemesCurvesNs430 X) : s.SchemesCurvesNs234 s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  prop_fld_2178 := by rw [Iso.refl_hom, Category.id_comp]
  prop_fld_1066 := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  prop_fld_102 := fun i _ => schemes_curves_eq_of_scheme_lem_226 s i

structure SchemesCurvesNs430.SchemeStruct8 {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : SchemesCurvesNs430 Y₁) (t₂ : SchemesCurvesNs430 Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  prop_fld_2178 : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  prop_fld_1066 : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  prop_fld_102 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def SchemesCurvesNs430.SchemesCurvesNs234.schemeDef_166 {X : Scheme.{u}} {s₁ s₂ : SchemesCurvesNs430 X}
    (e : s₁.SchemesCurvesNs234 s₂) : SchemesCurvesNs430.SchemeStruct8 (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  prop_fld_2178 := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.prop_fld_2178
  prop_fld_1066 := e.prop_fld_1066
  prop_fld_102 := e.prop_fld_102

private theorem ideal_eq_of_scheme_lem_120 {X : Scheme.{u}} :
    SchemesCurvesNs932.idealSchemeIdealDef ([] : List X.IdealSheafData) = [] := rfl

private theorem ideal_eq_of_scheme_lem_82 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef ((⊤ : X.IdealSheafData) :: L)
      = SchemesCurvesNs932.idealSchemeIdealDef L := by
  simp [SchemesCurvesNs932.idealSchemeIdealDef]

private theorem schemes_curves_prop_of_ideal_scheme_lem_128 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef (D :: L) = D :: SchemesCurvesNs932.idealSchemeIdealDef L := by
  simp [SchemesCurvesNs932.idealSchemeIdealDef, h]

private theorem schemes_curves_eq_of_ideal_scheme_lem_944 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    SchemesCurvesNs932.idealSchemeIdealDef [D] = [D] := by
  rw [schemes_curves_prop_of_ideal_scheme_lem_128 h, ideal_eq_of_scheme_lem_120]

theorem SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_868 {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : SchemesCurvesNs932.SchemesCurvesNs256 (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    SchemesCurvesNs932.SchemesCurvesNs256 (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906,
    schemes_curves_eq_of_ideal_scheme_lem_944 h₁, schemes_curves_eq_of_ideal_scheme_lem_944 h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14]
    exact hA
  · simpa using hB

theorem SchemesCurvesNs932.ideal_not_of_scheme_lem {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ SchemesCurvesNs932.SchemesCurvesNs256 ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro h_zmod_eq_hyp_14
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h_zmod_eq_hyp_14
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, schemes_curves_eq_of_ideal_scheme_lem_944 h,
    ideal_eq_of_scheme_lem_120] at h_zmod_eq_hyp_14
  have hlen := congrArg List.length h_zmod_eq_hyp_14
  simp [List.length_append] at hlen

end SchemesCurvesNs936

end
