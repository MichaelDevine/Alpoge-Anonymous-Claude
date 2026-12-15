import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart15
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme4
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_eq_lem_1940 {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem schemes_curves_prop_of_ideal_scheme_lem_502 {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : SchemesCurvesNs932.SchemesCurvesNs256 A B) :
    SchemesCurvesNs932.SchemesCurvesNs256 (A.map g) (B.map g) := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h ⊢
  unfold SchemesCurvesNs932.idealSchemeIdealDef at h ⊢
  refine schemes_curves_eq_lem_1940 _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1072 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : SchemesCurvesNs932.SchemesCurvesNs256 (A.eraseIdx a) (B.eraseIdx b)) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (A.length - 1)
        ((List.map (idealIdealSchemeDef_4 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [idealIdealSchemeDef_24 (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (idealIdealSchemeDef_4 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [idealIdealSchemeDef_24 (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => idealIdealSchemeDef_4 (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show idealIdealSchemeDef_4 (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := schemes_curves_le_of_ideal_scheme_lem_156 (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (idealIdealSchemeDef_4 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [idealIdealSchemeDef_24 (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => idealIdealSchemeDef_4 (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        idealIdealSchemeDef_4 (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have mvpoly_poly_coeff_eq_lem_106 : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (mvpoly_poly_coeff_eq_lem_106 _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact schemes_curves_prop_of_ideal_scheme_lem_502 (fun D : X.IdealSheafData => idealIdealSchemeDef_4 (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem schemes_curves_eq_of_ideal_lem_10 (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    idealDef_6 (T.idealDef_138 L₂) j₂ hj₂ = idealDef_6 (T.idealDef_138 L₁) j₁ hj₁ := by
  unfold idealDef_6
  rw [schemes_curves_eq_of_ideal_lem_432 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem schemes_curves_prop_of_ideal_lem_242 (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (L₂.length - 1) ((idealDef_294 (T.idealDef_138 L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((idealDef_294 (T.idealDef_138 L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold idealDef_294
  rw [schemes_curves_eq_of_ideal_lem_432 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact schemes_curves_eq_of_ideal_scheme_lem_1072
    (idealDef_124 (T.idealDef_138 L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ h_step_hyp_35208

theorem schemes_curves_eq_lem_2612 : IdealSurjStruct.{u} :=
  ⟨scheme_prop_lem_4, surj_scheme_prop_lem_4, schemes_curves_eq_of_ideal_lem_10, schemes_curves_prop_of_ideal_lem_242⟩

end SchemesCurvesNs70

end SchemesCurvesNs936

end
