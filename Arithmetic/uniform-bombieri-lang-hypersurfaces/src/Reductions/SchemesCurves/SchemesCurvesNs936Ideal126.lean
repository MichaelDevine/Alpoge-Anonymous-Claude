import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

noncomputable abbrev idealDef_126 (T : SchemesCurvesNs932.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev idealDef_74 (T : SchemesCurvesNs932.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem ideal_lt_lem_2 (T : SchemesCurvesNs932.{u}) : idealDef_74 T = T.boundary := by
  simp [idealDef_74]

noncomputable abbrev idealDef_6 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  mvpolyPolyDef_18 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)) T.mult

noncomputable abbrev idealDef_294 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) ++
    [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)]

noncomputable def idealDef_26 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (idealDef_18 T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    SchemesCurvesNs430 T.scheme :=
  letI := hdn.2
  closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430
    hres hno hpr

theorem abs_scheme_subset_lem (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}) :
    idealDef_124 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  abs_scheme_subset_lem_2 T j hj h

theorem schemes_curves_eq_of_abs_lem_2 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}) :
    idealDef_124 T j hj = ⊤ :=
  schemes_curves_eq_of_abs_lem T j hj h

theorem schemes_curves_prop_lem_1466 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj = ⊤)
    (hdn : (idealDef_18 T j hj (idealDef_126 T) (idealDef_74 T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj (idealDef_126 T)
      (idealDef_74 T)) hdn.1)).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (idealDef_26 hres hno T alg j hj (idealDef_126 T) (idealDef_74 T) hdn hpr).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    matrix_linear_eq_lem_192 hres hno T alg j =
      ((idealDef_26 hres hno T alg j hj (idealDef_126 T) (idealDef_74 T) hdn hpr).idealSchemeDef_92
        T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 := by
  have := hdn.2
  refine (schemes_curves_eq_lem_1662 hres hno T alg j hj hcs IsConvexMeasureExistsPred82).trans ?_
  exact schemes_curves_prop_of_ideal_lem_174 hres hno T alg j hj (idealDef_126 T) (idealDef_74 T) id
    hdn.1 hpr artin_galois_eq_lem_782

theorem schemes_curves_prop_lem_1186 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (hdn : (idealDef_18 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj (idealDef_6 T j hj) (idealDef_294 T j hj))
        hdn.1)).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_26 hres hno T alg j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
          hdn hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    matrix_linear_eq_lem_192 hres hno T alg j =
      ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
          (idealDef_26 hres hno T alg j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
            hdn hpr)).idealSchemeDef_92
        T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 := by
  have := hdn.2
  refine (schemes_curves_eq_lem_1790 hres hno T alg j hj hcs IsConvexMeasureExistsPred82 hb).trans ?_
  exact schemes_curves_prop_of_ideal_lem_174 hres hno T alg j hj (idealDef_6 T j hj) (idealDef_294 T j hj)
    (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb) hdn.1 hpr artin_galois_eq_lem_782

end SchemesCurvesNs70

end SchemesCurvesNs936
