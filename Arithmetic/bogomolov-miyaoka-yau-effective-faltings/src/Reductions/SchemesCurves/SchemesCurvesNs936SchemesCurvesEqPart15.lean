import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_826 (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem schemes_curves_eq_of_ideal_scheme_lem_126 {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem schemes_curves_eq_of_ideal_scheme_lem_896 {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_440 {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 A B) :
    SchemesCurvesNs932.SchemesCurvesNs256 A (B.map fun D => D.comap (𝟙 X)) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_826]; exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_218 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem schemes_curves_eq_of_ideal_scheme_lem_166 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem schemes_curves_prop_of_scheme_lem_808 {X : Scheme.{u}} (A B : SchemesCurvesNs174 X)
    (h : SchemesCurvesNs138 (𝟙 X) A B) : A.SchemesCurvesNs26 B := by
  unfold SchemesCurvesNs138 at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold SchemesCurvesNs174.SchemesCurvesNs26
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace SchemesCurvesNs70

theorem schemes_curves_eq_of_ideal_lem_432 (T : SchemesCurvesNs932.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    idealDef_124 (T.idealDef_138 L₁) j₁ hj₁ = idealDef_124 (T.idealDef_138 L₂) j₂ hj₂ := by
  rw [schemes_curves_eq_lem_3634 (T.idealDef_138 L₁) j₁ hj₁,
    schemes_curves_eq_lem_3634 (T.idealDef_138 L₂) j₂ hj₂]
  show idealIdealSchemeDef_36 T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = idealIdealSchemeDef_36 T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure IdealSurjStruct : Prop where
  scheme_fld_22 : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  schemes_curves_eq_of_ideal_lem_10 :
    ∀ (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      idealDef_6 (T.idealDef_138 L₂) j₂ hj₂ = idealDef_6 (T.idealDef_138 L₁) j₁ hj₁
  schemes_curves_prop_of_ideal_lem_242 :
    ∀ (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      SchemesCurvesNs932.SchemesCurvesNs256
        (List.take (L₂.length - 1) ((idealDef_294 (T.idealDef_138 L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((idealDef_294 (T.idealDef_138 L₁) j₁ hj₁).eraseIdx j₁))

private theorem schemes_curves_prop_of_ideal_surj_lem_18 (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (S : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (idealDef_18 S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (idealDef_18 S j hj I₀ E₀).schemesCurvesDef_52 = D'.subschemeι ≫ S.schemesCurvesDef_52)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (coreArithmeticDef_2274 : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap ψ)
        (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F))
    (hV₁ : (idealDef_18 S j hj I₀ E₀).CoreArithmeticModelNs)
    (hd₁ : (idealDef_18 S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.schemesCurvesDef_52) (I₀'.comap D'.subschemeι)
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F)).CoreArithmeticModelNs)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.schemesCurvesDef_52) (I₀'.comap D'.subschemeι)
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F)).dim < n) :
    SchemesCurvesNs138 ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.schemesCurvesDef_52) (I₀'.comap D'.subschemeι)
        (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F))).toSchemesCurvesNs174
      (L (idealDef_18 S j hj I₀ E₀)).toSchemesCurvesNs174 := by
  rw [← coreArithmeticDef_2274] at hV₂ hd₂ ⊢
  have h_step_hyp_50662 : SchemesCurvesNs932.SchemesCurvesNs256
      ((idealDef_18 S j hj I₀ E₀).schemeDef_36 D'.subscheme
        (D'.subschemeι ≫ S.schemesCurvesDef_52) ψ).boundary
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F) := h_step_hyp_35208
  have h_step_hyp_34172 : (((idealDef_18 S j hj I₀ E₀).schemeDef_36 D'.subscheme
      (D'.subschemeι ≫ S.schemesCurvesDef_52) ψ).idealDef_138
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F)).CoreArithmeticModelNs := hV₂
  have core_arithmetic_prop_of_abs_lem_6 : (((idealDef_18 S j hj I₀ E₀).schemeDef_36 D'.subscheme
      (D'.subschemeι ≫ S.schemesCurvesDef_52) ψ).idealDef_138
      (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.val_fld_3690 (idealDef_18 S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.schemesCurvesDef_52) ψ hq (List.map (fun complexAnalyticDef_62 => complexAnalyticDef_62.comap D'.subschemeι) F)
    h_step_hyp_50662 h_step_hyp_34172 core_arithmetic_prop_of_abs_lem_6

theorem schemes_curves_prop_of_ideal_lem_194
    (hbc : SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : IdealSurjStruct.{u})
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (h_step_hyp_24462 : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (L₂.length - 1) (h_step_hyp_24462.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (idealDef_18 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀).CoreArithmeticModelNs)
    (hd₁ : (idealDef_18 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (idealDef_18 (T.idealDef_138 L₂) j₂ hj₂ I₀' h_step_hyp_24462).CoreArithmeticModelNs)
    (hd₂ : (idealDef_18 (T.idealDef_138 L₂) j₂ hj₂ I₀' h_step_hyp_24462).dim < n) :
    SchemesCurvesNs138
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (idealDef_18 (T.idealDef_138 L₂) j₂ hj₂ I₀' h_step_hyp_24462)).toSchemesCurvesNs174
      (L (idealDef_18 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀)).toSchemesCurvesNs174 := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have h_step_hyp_61696 : AlgebraicGeometry.Smooth (𝟙 T.scheme) := h_coeff_eq_hyp_48.scheme_fld_22 T.scheme
  have h_surj_hyp_74 : AlgebraicGeometry.Surjective (𝟙 T.scheme) := h_coeff_eq_hyp_48.surjective_id T.scheme
  have hsq := schemes_curves_prop_of_ideal_scheme_lem_212 hbc (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have h_step_hyp_21462 : AlgebraicGeometry.Smooth
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.schemes_curves_prop_of_scheme_lem_814 T.scheme T.scheme
      ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip h_step_hyp_61696
  have hsur : AlgebraicGeometry.Surjective
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @surj_prop_of_scheme_lem_20 T.scheme T.scheme
      ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) h_surj_hyp_74 hsq.flip
  have hw : (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.idealDef_138 L₁).schemesCurvesDef_52
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.idealDef_138 L₁).schemesCurvesDef_52 :=
    congrArg (fun f => f ≫ (T.idealDef_138 L₁).schemesCurvesDef_52) hw
  have hq : (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (idealDef_18 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀).schemesCurvesDef_52
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.idealDef_138 L₁).schemesCurvesDef_52 :=
    (Category.assoc _ _ _).symm.trans h2
  refine @schemes_curves_prop_of_ideal_surj_lem_18 n L O hL (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) h_step_hyp_21462 hsur hq I₀'
    (List.take (L₂.length - 1) (h_step_hyp_24462.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact schemes_curves_eq_of_ideal_scheme_lem_828 (𝟙 T.scheme) ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (schemes_curves_eq_of_ideal_scheme_lem_820 (𝟙 T.scheme)
      ((T.idealDef_138 L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (h_step_hyp_24462.eraseIdx j₂)) hE).symm

theorem schemes_curves_prop_of_ideal_lem_170
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (hbc : SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : IdealSurjStruct.{u})
    (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.idealDef_138 L₁).CoreArithmeticModelNs)
    (h_step_hyp_58146 : (T.idealDef_138 L₁).dim ≤ n)
    (h_step_hyp_29690 : (T.idealDef_138 L₁).IsSchemesCurvesIffPred20)
    (h_step_hyp_27188 : (T.idealDef_138 L₁).IsSchemesCurvesPropPred64 hV₁.val_fld_6262)
    (h_eq_hyp_7640 : (IsIdealAbsIdealIffPred2 (T.idealDef_138 L₁).ideal (T.idealDef_138 L₁).mult).Nonempty)
    (hV₂ : (T.idealDef_138 L₂).CoreArithmeticModelNs)
    (h_le_hyp_14974 : (T.idealDef_138 L₂).dim ≤ n)
    (h_step_hyp_32062 : (T.idealDef_138 L₂).IsSchemesCurvesIffPred20)
    (h_step_hyp_54388 : (T.idealDef_138 L₂).IsSchemesCurvesPropPred64 hV₂.val_fld_6262)
    (h_eq_hyp_9168 : (IsIdealAbsIdealIffPred2 (T.idealDef_138 L₂).ideal (T.idealDef_138 L₂).mult).Nonempty)
    (IsConvexMeasureExistsPred82 : idealDef_124 (T.idealDef_138 L₁) j₁ hj₁ = ⊤) :
    SchemesCurvesNs138
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ (idealDef_126 (T.idealDef_138 L₁))
        (idealDef_74 (T.idealDef_138 L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (schemesCurvesDef_760 (T.idealDef_138 L₂) j₂ hj₂)).toSchemesCurvesNs174
      (L (schemesCurvesDef_760 (T.idealDef_138 L₁) j₁ hj₁)).toSchemesCurvesNs174 := by
  have h_step_hyp_23534 : idealDef_124 (T.idealDef_138 L₂) j₂ hj₂ = ⊤ := by
    rw [← schemes_curves_eq_of_ideal_lem_432 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact IsConvexMeasureExistsPred82
  have h_eq_hyp_6676 : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have h_eq_hyp_2596 : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← h_eq_hyp_6676]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← h_eq_hyp_2596]; simp
  have hI : idealDef_126 (T.idealDef_138 L₂)
      = (idealDef_126 (T.idealDef_138 L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (L₂.length - 1) ((idealDef_74 (T.idealDef_138 L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((idealDef_74 (T.idealDef_138 L₁)).eraseIdx j₁))) := by
    rw [ideal_lt_lem_2 (T.idealDef_138 L₂), ideal_lt_lem_2 (T.idealDef_138 L₁)]
    show SchemesCurvesNs932.SchemesCurvesNs256 (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, schemes_curves_eq_of_ideal_scheme_lem_826]
    exact h_step_hyp_35208
  have polynomial_rings_le_lem_1622 : (schemesCurvesDef_760 (T.idealDef_138 L₁) j₁ hj₁).CoreArithmeticModelNs :=
    h_step_hyp_52744.prop_fld_1954 (T.idealDef_138 L₁) hV₁ h_step_hyp_29690 h_step_hyp_27188 j₁ hj₁ IsConvexMeasureExistsPred82
  have h_step_hyp_15584 : (schemesCurvesDef_760 (T.idealDef_138 L₂) j₂ hj₂).CoreArithmeticModelNs :=
    h_step_hyp_52744.prop_fld_1954 (T.idealDef_138 L₂) hV₂ h_step_hyp_32062 h_step_hyp_54388 j₂ hj₂ h_step_hyp_23534
  have hda : (schemesCurvesDef_760 (T.idealDef_138 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 (T.idealDef_138 L₁) hV₁ h_eq_hyp_7640 j₁ hj₁
      (idealDef_126 (T.idealDef_138 L₁)) (idealDef_74 (T.idealDef_138 L₁))) h_step_hyp_58146
  have hdb : (schemesCurvesDef_760 (T.idealDef_138 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 (T.idealDef_138 L₂) hV₂ h_eq_hyp_9168 j₂ hj₂
      (idealDef_126 (T.idealDef_138 L₂)) (idealDef_74 (T.idealDef_138 L₂))) h_le_hyp_14974
  exact schemes_curves_prop_of_ideal_lem_194 hbc h_coeff_eq_hyp_48 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (idealDef_126 (T.idealDef_138 L₁)) (idealDef_74 (T.idealDef_138 L₁))
    (idealDef_126 (T.idealDef_138 L₂)) (idealDef_74 (T.idealDef_138 L₂))
    hI hE polynomial_rings_le_lem_1622 hda h_step_hyp_15584 hdb

theorem schemes_curves_prop_of_ideal_lem_300
    (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u}) (hL : SchemesCurvesNs734 (fun d => d < n) L O)
    (hbc : SchemeIdealSurjStruct.{u}) (h_coeff_eq_hyp_48 : IdealSurjStruct.{u})
    (T : SchemesCurvesNs932.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.idealDef_138 L₁).CoreArithmeticModelNs)
    (h_step_hyp_58146 : (T.idealDef_138 L₁).dim ≤ n)
    (h_step_hyp_29690 : (T.idealDef_138 L₁).IsSchemesCurvesIffPred20)
    (h_step_hyp_27188 : (T.idealDef_138 L₁).IsSchemesCurvesPropPred64 hV₁.val_fld_6262)
    (h_eq_hyp_7640 : (IsIdealAbsIdealIffPred2 (T.idealDef_138 L₁).ideal (T.idealDef_138 L₁).mult).Nonempty)
    (hV₂ : (T.idealDef_138 L₂).CoreArithmeticModelNs)
    (h_le_hyp_14974 : (T.idealDef_138 L₂).dim ≤ n)
    (h_step_hyp_32062 : (T.idealDef_138 L₂).IsSchemesCurvesIffPred20)
    (h_step_hyp_54388 : (T.idealDef_138 L₂).IsSchemesCurvesPropPred64 hV₂.val_fld_6262)
    (h_eq_hyp_9168 : (IsIdealAbsIdealIffPred2 (T.idealDef_138 L₂).ideal (T.idealDef_138 L₂).mult).Nonempty)
    (IsConvexMeasureExistsPred82 : idealDef_124 (T.idealDef_138 L₁) j₁ hj₁ ≠ ⊤) :
    SchemesCurvesNs138
      (idealSchemeDef_4 (T.idealDef_138 L₁) j₁ hj₁ (idealDef_6 (T.idealDef_138 L₁) j₁ hj₁)
        (idealDef_294 (T.idealDef_138 L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (schemes_curves_eq_of_ideal_scheme_lem_126 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ hj₂)).toSchemesCurvesNs174
      (L (schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ hj₁)).toSchemesCurvesNs174 := by
  have h_step_hyp_23534 : idealDef_124 (T.idealDef_138 L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← schemes_curves_eq_of_ideal_lem_432 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact IsConvexMeasureExistsPred82
  have hI := schemes_curves_eq_of_ideal_scheme_lem_896 (h_coeff_eq_hyp_48.schemes_curves_eq_of_ideal_lem_10 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := schemes_curves_eq_of_ideal_scheme_lem_440 (h_coeff_eq_hyp_48.schemes_curves_prop_of_ideal_lem_242 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_hyp_35208)
  have polynomial_rings_le_lem_1622 : (schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ hj₁).CoreArithmeticModelNs :=
    h_step_hyp_52744.prop_fld_1320 (T.idealDef_138 L₁) hV₁ h_step_hyp_29690 h_step_hyp_27188 j₁ hj₁ IsConvexMeasureExistsPred82
  have h_step_hyp_15584 : (schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ hj₂).CoreArithmeticModelNs :=
    h_step_hyp_52744.prop_fld_1320 (T.idealDef_138 L₂) hV₂ h_step_hyp_32062 h_step_hyp_54388 j₂ hj₂ h_step_hyp_23534
  have hda : (schemesCurvesDef_400 (T.idealDef_138 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 (T.idealDef_138 L₁) hV₁ h_eq_hyp_7640 j₁ hj₁
      (idealDef_6 (T.idealDef_138 L₁) j₁ hj₁)
      (idealDef_294 (T.idealDef_138 L₁) j₁ hj₁)) h_step_hyp_58146
  have hdb : (schemesCurvesDef_400 (T.idealDef_138 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_step_hyp_52744.schemes_curves_lt_of_ideal_lem_2 (T.idealDef_138 L₂) hV₂ h_eq_hyp_9168 j₂ hj₂
      (idealDef_6 (T.idealDef_138 L₂) j₂ hj₂)
      (idealDef_294 (T.idealDef_138 L₂) j₂ hj₂)) h_le_hyp_14974
  exact schemes_curves_prop_of_ideal_lem_194 hbc h_coeff_eq_hyp_48 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (idealDef_6 (T.idealDef_138 L₁) j₁ hj₁) (idealDef_294 (T.idealDef_138 L₁) j₁ hj₁)
    (idealDef_6 (T.idealDef_138 L₂) j₂ hj₂) (idealDef_294 (T.idealDef_138 L₂) j₂ hj₂)
    hI hE polynomial_rings_le_lem_1622 hda h_step_hyp_15584 hdb

structure SchemesCurvesStruct168 (hres : SchemesCurvesNs810.{u}) (n : ℕ)
    (L : SchemesCurvesNs54.{u}) : Prop where
  prop_fld_326 :
    ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (h_le_hyp_2000 : T.dim ≤ n) (h_step_hyp_7574 : T.IsSchemesCurvesIffPred20)
      (h_step_hyp_13184 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      SchemesCurvesNs932.SchemesCurvesNs256 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.idealDef_138 L₁).CoreArithmeticModelNs → (T.idealDef_138 L₂).CoreArithmeticModelNs →
      SchemesCurvesNs138 (𝟙 T.scheme)
        (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j₂ (T.idealDef_138 L₂)).toSchemesCurvesNs174)
        (((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j₁ (T.idealDef_138 L₁)).toSchemesCurvesNs174)

theorem schemes_curves_le_lem_144 (hres : SchemesCurvesNs810.{u}) (n : ℕ)
    (L : SchemesCurvesNs54.{u}) (h_coeff_eq_hyp_48 : SchemesCurvesStruct168 hres n L) :
    SchemesCurvesNs544 (fun d => d ≤ n) fun j => (schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j := by
  refine ⟨?_⟩
  intro T hdim hO hft h_step_hyp_40508 E₁ E₂ E₁' E₂' D h_step_hyp_15056 h_step_hyp_46500 hV1 hV2
  have h_eq_hyp_296 : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have h_eq_hyp_3682 : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have h_eq_hyp_5016 : (E₁' ++ D :: E₂').get ⟨E₁'.length, h_eq_hyp_3682⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, h_eq_hyp_296⟩ := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_218, schemes_curves_eq_of_ideal_scheme_lem_218]
  have hbe : SchemesCurvesNs932.SchemesCurvesNs256 ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_166, schemes_curves_eq_of_ideal_scheme_lem_166]
    exact h_step_hyp_15056.computable_eq_lem_22 h_step_hyp_46500
  have h_eq_hyp_1326 := h_coeff_eq_hyp_48.prop_fld_326 (T.idealDef_138 (E₁' ++ D :: E₂')) hV2
    hdim hO h_step_hyp_40508 (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length h_eq_hyp_3682 E₁.length h_eq_hyp_296
    h_eq_hyp_5016 hbe hV2 hV1
  exact schemes_curves_prop_of_scheme_lem_808 _ _ h_eq_hyp_1326

end SchemesCurvesNs70

end SchemesCurvesNs936

end
