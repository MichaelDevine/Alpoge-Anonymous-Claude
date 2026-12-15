import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem scheme_eq_of_closed_supp_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (closedSuppDef_2 ι s hres hno prop_fld_860 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (closedSuppDef ι s hres hno prop_fld_860).isoZero.hom := by
  have h1 : closedSuppDef_2 ι s hres hno prop_fld_860 0 = s.isoZero.hom ≫ ι :=
    schemes_curves_eq_of_closed_supp_lem_18 ι s hres hno prop_fld_860
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (closedSuppDef ι s hres hno prop_fld_860).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [schemes_curves_eq_of_closed_supp_lem_10]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem schemes_curves_lt_of_ideal_closed_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ h_step_hyp_17044 : j < ((closedSuppDef ι s hres hno prop_fld_860).idealAbsDef_24 E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (closedSuppDef_2 ι s hres hno prop_fld_860 t) =
          ((closedSuppDef ι s hres hno prop_fld_860).idealAbsDef_24 E t).get ⟨j, h_step_hyp_17044⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ h_step_hyp_17044
      simp only [List.get_eq_getElem] at hE ⊢
      rw [scheme_eq_of_closed_supp_lem]
      simp only [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462, List.getElem_map, hE]
  | succ n ih =>
      intro hn h_step_hyp_17044
      have hn' : n < s.length := hn
      have hjn : j < ((closedSuppDef ι s hres hno prop_fld_860).idealAbsDef_24 E n).length := by
        rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240]; omega
      rw [schemes_curves_eq_of_closed_supp_lem ι s hres hno prop_fld_860 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem schemes_curves_prop_of_ideal_closed_lem_32 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (h_step_hyp_17044 : j < ((closedSuppDef ι s hres hno prop_fld_860).idealAbsDef_24 E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (closedSuppDef_2 ι s hres hno prop_fld_860 t) =
      ((closedSuppDef ι s hres hno prop_fld_860).idealAbsDef_24 E t).get ⟨j, h_step_hyp_17044⟩ :=
  schemes_curves_lt_of_ideal_closed_lem ι s hres hno prop_fld_860 E j hj hE t ht h_step_hyp_17044

namespace SchemesCurvesNs70

variable (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})

theorem scheme_eq_lem_322 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).isoZero.hom := by
  have h0 := scheme_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem schemes_curves_prop_lem_636 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).isoZero.hom).comap
        ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 0) := by
  have h0 := scheme_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 0
      = (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr).isoZero.hom := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesNs430.schemes_curves_eq_lem_2310,
      SchemesCurvesNs430.schemes_curves_eq_lem_4080]
    exact rfl
  rw [hA, hB]
  exact h0

theorem schemes_curves_prop_lem_1504 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_5994 : T.IsSchemesCurvesIffPred20) (h_step_hyp_20654 : T.IsSchemesCurvesPropPred64 hV.val_fld_6262)
    (j : ℕ) (hj : j < T.boundary.length) (h_step_hyp_61392 : idealDef_124 T j hj = ⊤)
    (h_step_hyp_39274 : (schemesCurvesDef_760 T j hj).CoreArithmeticModelNs)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    IsIdealSchemePropPred2 ((schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr t)) := by
  have h_step_hyp_17044 : j < ((closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr).idealAbsDef_24 T.boundary t).length := by
    rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240]; omega
  have htS : t ≤ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]; exact ht
  have det_exists_lem_30 : AlgebraicGeometry.Scheme.Hom.ker
      (closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t) =
      ((closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr).idealAbsDef_24 T.boundary t).get
          ⟨j, h_step_hyp_17044⟩ :=
    schemes_curves_prop_of_ideal_closed_lem_32 (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS h_step_hyp_17044
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).boundary t =
      (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr).idealAbsDef_24 T.boundary t := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_314, SchemesCurvesNs430.schemes_curves_eq_lem_2720]
    exact rfl
  have matrix_linear_eq_lem_8968 : (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).length =
      s.toSchemesCurvesNs174.length := by
    have hh := schemes_curves_eq_of_closed_supp_lem_20 (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732] at hh
    exact hh
  have h_le_hyp_1820 : t ≤ (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).toSchemesCurvesNs174.length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562, SchemesCurvesNs430.schemes_curves_eq_lem_3320, matrix_linear_eq_lem_8968]
    exact ht
  have h_step_hyp_59650 := SchemesCurvesNs590.schemes_curves_le_lem_456 ideal_scheme_eq_lem_54 hV
    (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782) t h_le_hyp_1820
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t) ∈
      (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr).idealAbsDef_24 T.boundary t := by
    rw [det_exists_lem_30]
    exact List.getElem_mem _
  have core_arithmetic_eq_of_matrix_lem_356 : AlgebraicGeometry.Scheme.Hom.ker
      (closedSuppDef_2 (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t) ∈
      (schemesCurvesDef_430 hres hno T j hj s hpr artin_galois_eq_lem_782).boundary t := by
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]
    exact key
  exact ((schemes_curves_prop_of_ideal_scheme_lem_582 _ _).mp h_step_hyp_59650).1 _ core_arithmetic_eq_of_matrix_lem_356

end SchemesCurvesNs70

end SchemesCurvesNs936

end
