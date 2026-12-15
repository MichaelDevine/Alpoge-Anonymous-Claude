import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_closed_scheme_lem_34 {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : SchemesCurvesNs174 S) (B' : SchemesCurvesNs174 X)
    (h : SchemesCurvesNs960 ι (SchemesCurvesNs430.schemesCurvesDef_538 B).schemesCurvesDef_28 B') : SchemesCurvesNs960 ι B B' := by
  unfold SchemesCurvesNs960 at h ⊢
  simp only [SchemesCurvesNs430.schemes_curves_eq_lem_3706] at h
  exact h

private theorem schemes_curves_prop_lem_1540 (L : SchemesCurvesNs54.{u}) {A B : SchemesCurvesNs932.{u}} (h : A = B) :
    HEq ((L A).toSchemesCurvesNs174) ((L B).toSchemesCurvesNs174) := by
  subst h
  exact HEq.rfl

theorem schemes_curves_prop_of_closed_scheme_lem_76 {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (IsAbsExistsPred92 : SchemesCurvesNs174 S) (B : SchemesCurvesNs174 X)
    (hBS : IsAbsExistsPred92.length = 0) (hB : B.length = 0) :
    SchemesCurvesNs960 ι IsAbsExistsPred92 B := by
  have key : ∀ i : ℕ, i ≤ IsAbsExistsPred92.length → i = 0 := by
    intro i hi
    omega
  unfold SchemesCurvesNs960
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg IsAbsExistsPred92.IsAbsEqPred4 (key i hi)) ≫ IsAbsExistsPred92.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.IsAbsEqPred4 (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem schemes_curves_prop_of_closed_scheme_lem_18 (T : SchemesCurvesNs932.{u}) (s : T.ArtinGaloisNs56)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : SchemesCurvesNs174 Y)
    (h : SchemesCurvesNs960 ι (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.schemesCurvesDef_28 B) :
    SchemesCurvesNs960 ι s.toSchemesCurvesNs174 B := by
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2298] at h
  exact schemes_curves_prop_of_closed_scheme_lem_34 ι s.toSchemesCurvesNs174 B h

namespace SchemesCurvesNs70

theorem schemes_curves_eq_of_ideal_lem_22 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (core_arithmetic_eq_of_has_deriv_lem : T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (SchemesCurvesNs70.idealDef_126 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold SchemesCurvesNs70.idealDef_126
  rw [Scheme.IdealSheafData.comap_id, core_arithmetic_eq_of_has_deriv_lem]
  exact schemes_curves_eq_of_ideal_closed_lem_22 _ J

theorem schemes_curves_eq_lem_2678 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((SchemesCurvesNs70.idealDef_74 T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold SchemesCurvesNs70.idealDef_74
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem schemes_curves_eq_of_ideal_lem_440 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (core_arithmetic_eq_of_has_deriv_lem : T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    SchemesCurvesNs70.schemesCurvesDef_760 T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_22 T j hj J core_arithmetic_eq_of_has_deriv_lem
  have h2 := SchemesCurvesNs70.schemes_curves_eq_lem_2678 T j hj
  unfold SchemesCurvesNs70.schemesCurvesDef_760 SchemesCurvesNs70.idealDef_18 SchemesCurvesNs932.subst
  rw [h1, h2]

end SchemesCurvesNs70

theorem schemes_curves_prop_of_ideal_lem_326 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_52744 : SchemesCurvesStruct208 hres schemes_curves_eq_lem_3704)
    (n : ℕ) (L O : SchemesCurvesNs54.{u})
    (hL : SchemesCurvesNs734 (fun d => d < n) L O) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (hO : T.IsSchemesCurvesIffPred20)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52, T.IsSchemesCurvesPropPred64 hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (h_mem_hyp_1362 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).CoreArithmeticModelNs)
    (h_step_hyp_18168 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (core_arithmetic_eq_of_has_deriv_lem : T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    SchemesCurvesNs960 (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toSchemesCurvesNs174
      ((schemesCurvesDef_550 hres).coreArithmeticDef_1946 L j T).toSchemesCurvesNs174 := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemesCurvesNs70.schemes_curves_prop_lem_508 T hV
  by_cases hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (supp_iff_of_ideal_lem_2 T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have h_step_hyp_28050 : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 T.ideal).mpr hsupp
    have h_step_hyp_53178 : J = ⊤ := by
      have h2 : (idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        schemes_curves_eq_of_ideal_closed_lem_22 (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← core_arithmetic_eq_of_has_deriv_lem, h_step_hyp_28050] at h2
      rw [← h2]
      simp
    have h0 : IsIdealAbsIdealIffPred2 (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [ideal_eq_lem_438]
    have h_le_hyp_12658 : IsIdealAbsIdealIffPred2
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_38, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_872, h_step_hyp_53178, hm]
      exact h0
    refine schemes_curves_prop_of_closed_scheme_lem_76 _ _ _ ?_ ?_
    · exact hL.val_fld_4784 _ h_mem_hyp_1362 (lt_of_lt_of_le h_step_hyp_18168 hdim) h_le_hyp_12658
    · exact schemes_curves_eq_zero_lem_98 hres n L j T hV hdim hO
        (hD hV.val_fld_6262) hj hcs
  · have h_step_hyp_57156 : SchemesCurvesNs70.idealDef_124 T j hj = ⊤ :=
      h_step_hyp_52744.schemes_curves_prop_of_ideal_lem_230 T hV j hj J hm h_mem_hyp_1362 core_arithmetic_eq_of_has_deriv_lem
    rcases SchemesCurvesNs70.schemes_curves_exists_lem_228 hres h_step_hyp_52744 L j T hV hj hO
        (hD hV.val_fld_6262) hcs with
      ⟨-, hpr, h_eq_hyp_7102, core_arithmetic_exists_lem_630⟩ | ⟨coeff_ne_zero_of_val_lem, -⟩
    · have hT : SchemesCurvesNs70.schemesCurvesDef_760 T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        SchemesCurvesNs70.schemes_curves_eq_of_ideal_lem_440 T j hj J core_arithmetic_eq_of_has_deriv_lem
      have h_mem_hyp_4022 : HEq ((L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toSchemesCurvesNs174) := schemes_curves_prop_lem_1540 L hT
      have hE : (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)).toSchemesCurvesNs174 =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toSchemesCurvesNs174 := eq_of_heq h_mem_hyp_4022
      rw [schemes_curves_eq_lem_576, core_arithmetic_exists_lem_630 h_eq_hyp_7102, ← hE,
        SchemesCurvesNs430.schemes_curves_eq_lem_274]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @schemes_curves_prop_of_closed_scheme_lem_18 (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)
        (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (schemes_curves_prop_of_closed_supp_lem_4 (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (L (SchemesCurvesNs70.schemesCurvesDef_760 T j hj))).toSchemesCurvesNs430
          hres schemes_curves_eq_lem_3704 hpr)
    · exact absurd h_step_hyp_57156 coeff_ne_zero_of_val_lem

end SchemesCurvesNs936

end
