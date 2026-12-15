import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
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

theorem schemes_curves_eq_of_ideal_closed_lem_30
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (idealIdealSchemeDef_24 p (Z.map i)).comap i' = idealIdealSchemeDef_24 q Z := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, schemes_curves_eq_of_ideal_closed_lem_22]

theorem schemes_curves_prop_of_ideal_closed_lem_2
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (h_step_hyp_53988 : SchemesCurvesNs714 (idealIdealSchemeDef_24 q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : idealIdealSchemeDef_24 p (Z.map i) ^ m * A' = A.comap p)
    (matrix_eq_zero_lem_168 : idealIdealSchemeDef_24 q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (idealIdealSchemeDef_24 p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
    schemes_curves_eq_of_ideal_closed_lem_30 i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : idealIdealSchemeDef_24 q Z ^ m * A'.comap i' = idealIdealSchemeDef_24 q Z ^ m * J' := by
    rw [h1, matrix_eq_zero_lem_168]
  exact (h_step_hyp_53988.pow m).schemes_curves_eq_of_ideal_lem_188 h2

namespace SchemesCurvesNs70

variable (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)

theorem schemes_curves_eq_lem_716 (t : ℕ) :
    idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t =
      s.schemesCurvesDef_78 t ≫ idealDef_80 hres hno T j hj I₀ E₀ s hpr t :=
  schemes_curves_eq_of_closed_supp_lem_2 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t

instance h_step_hyp_51148 (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) :=
  closed_prop_of_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t

theorem schemes_curves_eq_lem_2118 :
    idealDef_80 hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  schemes_curves_eq_of_closed_supp_lem_18 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr

private theorem schemes_curves_eq_lem_3254 :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (schemes_curves_eq_of_closed_supp_lem_10 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr)

theorem schemes_curves_exists_of_ideal_lem_26 (t : ℕ) (ht : t ≤ s.length)
    (log_height_le_lem_26 : ∀ i < t, ∃ B : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      idealIdealSchemeDef_24 ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i)
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult i).comap
          ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht log_height_le_lem_26
  induction t with
  | zero =>
    intro ht log_height_le_lem_26
    have e1 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult 0).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (idealDef_80 hres hno T j hj I₀ E₀ s hpr 0 ≫
            (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : idealDef_80 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [schemes_curves_eq_lem_3254 hres hno T j hj I₀ E₀ s hpr,
        schemes_curves_eq_lem_2118 hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have matrix_linear_eq_lem_9940 : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans matrix_linear_eq_lem_9940.symm)
  | succ t IH =>
    intro ht log_height_le_lem_26
    have primeSpectrumIdealPrimeDef : t < s.length := ht
    have h_mem_hyp_962 : ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
        (idealDef_80 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => log_height_le_lem_26 i (Nat.lt_succ_of_lt hi))
    have h0 := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_278 (idealDef_220 hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (log_height_le_lem_26 t (Nat.lt_succ_self t))
    rw [schemes_curves_eq_of_ideal_lem_422 hres hno T j hj I₀ E₀ s hpr t] at h0
    have matrix_eq_zero_lem_168 : idealIdealSchemeDef_24 (s.schemesCurvesDef_78 t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t).comap
          (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)).comap (s.schemesCurvesDef_78 t) := by
      rw [h_mem_hyp_962]
      exact s.prop_fld_1732 t primeSpectrumIdealPrimeDef
    exact schemes_curves_prop_of_ideal_closed_lem_2
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr t)
      (idealDef_80 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).map t) (s.schemesCurvesDef_78 t)
      (schemes_curves_eq_lem_716 hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (schemes_curves_prop_of_ideal_scheme_lem_522 (s.schemes_curves_prop_lem_1402 t primeSpectrumIdealPrimeDef)) T.mult
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult t)
      ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).idealAbsDef_8 I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 matrix_eq_zero_lem_168

end SchemesCurvesNs70

end SchemesCurvesNs936

end
