import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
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

namespace SchemesCurvesNs430

def idealAbsSchemeDef {X : Scheme.{u}} (d : SchemesCurvesNs430 X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def idealAbsDef {X : Scheme.{u}} (d : SchemesCurvesNs430 X) :
    (i : ℕ) → d.idealAbsSchemeDef (i + 1) ⟶ d.idealAbsSchemeDef i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def idealAbsDef_32 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.idealAbsSchemeDef i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem schemes_curves_prop_of_ideal_scheme_lem_400 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (d : SchemesCurvesNs430 X) (i : ℕ) (hi : i < d.length + 1) :
    SchemesCurvesNs742 (d.idealAbsDef i) (d.idealAbsDef_32 Z i) := by
  cases i with
  | zero =>
      have h := IsConvexMeasureExistsPred82.schemes_curves_prop_of_scheme_lem_324 d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.prop_fld_1030 n (by omega)

def idealSchemeDef_78 {X : Scheme.{u}} (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z)
    (d : SchemesCurvesNs430 X) : SchemesCurvesNs430 X where
  length := d.length + 1
  obj := d.idealAbsSchemeDef
  map := d.idealAbsDef
  isoZero := Iso.refl X
  center := d.idealAbsDef_32 Z
  prop_fld_1030 := fun i hi => schemes_curves_prop_of_ideal_scheme_lem_400 Z IsConvexMeasureExistsPred82 d i hi

section h_step_hyp_56684

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (d : SchemesCurvesNs430 X)

@[simp] theorem schemes_curves_eq_lem_1514 : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).length = d.length + 1 := rfl

@[simp] theorem schemes_curves_eq_lem_1728 : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).obj 0 = X := rfl

@[simp] theorem schemes_curves_eq_lem_490 (n : ℕ) : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).obj (n + 1) = d.obj n := rfl

@[simp] theorem schemes_curves_eq_lem_4080 : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map 0 = d.isoZero.hom := rfl

@[simp] theorem schemes_curves_eq_lem_2086 (n : ℕ) : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).map (n + 1) = d.map n := rfl

@[simp] theorem schemes_curves_eq_lem_3612 : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).isoZero = Iso.refl X := rfl

@[simp] theorem schemes_curves_eq_lem_108 : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).center 0 = Z := rfl

@[simp] theorem scheme_eq_lem_2 (n : ℕ) : (idealSchemeDef_78 Z IsConvexMeasureExistsPred82 d).center (n + 1) = d.center n := rfl

end h_step_hyp_56684

def IsSuppSchemeLtPred {S : Scheme.{u}} (d : SchemesCurvesNs430 S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end SchemesCurvesNs430

namespace SchemesCurvesNs70

def schemesCurvesDef_592 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}

noncomputable def idealDef_124 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem abs_scheme_subset_lem_2 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}) :
    idealDef_124 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem schemes_curves_eq_of_abs_lem (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult}) :
    idealDef_124 T j hj = ⊤ := by
  exact dif_neg h

noncomputable def idealDef_18 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : SchemesCurvesNs932.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def core_arithmetic_prop_lem_28 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemesCurvesNs430 T.scheme → SchemesCurvesNs430 T.scheme) : T.ArtinGaloisNs56 :=
  if hdn : (idealDef_18 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430.IsSuppSchemeLtPred then
      if artin_galois_eq_lem_782 : (pre (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430
          hres hno hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary then
        ((pre (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
            (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430
            hres hno hpr)).idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138
      else idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
    else idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  else idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

theorem schemes_curves_prop_of_ideal_lem_174 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemesCurvesNs430 T.scheme → SchemesCurvesNs430 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (idealDef_18 T j hj I₀ E₀).dim < T.dim)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (pre (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430
        hres hno hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    core_arithmetic_prop_lem_28 hres hno T alg j hj I₀ E₀ pre =
      ((pre (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
          (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430
          hres hno hpr)).idealSchemeDef_92 T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782).schemesCurvesDef_138 := by
  have h1 : (idealDef_18 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos artin_galois_eq_lem_782))

theorem schemes_curves_eq_of_ideal_lem_42 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemesCurvesNs430 T.scheme → SchemesCurvesNs430 T.scheme)
    (h : ¬ ((idealDef_18 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    core_arithmetic_prop_lem_28 hres hno T alg j hj I₀ E₀ pre =
      idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  unfold core_arithmetic_prop_lem_28
  exact dif_neg h

theorem schemes_curves_prop_of_ideal_lem_284 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemesCurvesNs430 T.scheme → SchemesCurvesNs430 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (idealDef_18 T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    core_arithmetic_prop_lem_28 hres hno T alg j hj I₀ E₀ pre =
      idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  have hdn : (idealDef_18 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have h_not_hyp_156 : ¬ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj I₀ E₀) hdn.1)).toSchemesCurvesNs430.IsSuppSchemeLtPred := hpr
  unfold core_arithmetic_prop_lem_28
  rw [dif_pos hdn, dif_neg h_not_hyp_156]

theorem schemes_curves_prop_of_ideal_lem_318 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : SchemesCurvesNs430 T.scheme → SchemesCurvesNs430 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (idealDef_18 T j hj I₀ E₀).dim < T.dim)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : ¬ (pre (closedSuppDef (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (alg (idealDef_18 T j hj I₀ E₀) hdim)).toSchemesCurvesNs430
        hres hno hpr)).SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    core_arithmetic_prop_lem_28 hres hno T alg j hj I₀ E₀ pre =
      idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  have h1 : (idealDef_18 T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg artin_galois_eq_lem_782))

noncomputable def matrix_linear_eq_lem_192 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) : T.ArtinGaloisNs56 :=
  if hj : j < T.boundary.length then
    if IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme) then
      idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
    else
      if idealDef_124 T j hj = ⊤ then
        core_arithmetic_prop_lem_28 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj) then
          core_arithmetic_prop_lem_28 hres hno T alg j hj
            (mvpolyPolyDef_18 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) ++
              [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)])
            (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb)
        else idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  else idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary

theorem schemes_curves_eq_lem_3078 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    matrix_linear_eq_lem_192 hres hno T alg j = idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  unfold matrix_linear_eq_lem_192
  exact dif_neg hj

theorem schemes_curves_eq_lem_2146 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    matrix_linear_eq_lem_192 hres hno T alg j = idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  unfold matrix_linear_eq_lem_192
  rw [dif_pos hj, if_pos hcs]

theorem schemes_curves_eq_lem_1662 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj = ⊤) :
    matrix_linear_eq_lem_192 hres hno T alg j =
      core_arithmetic_prop_lem_28 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold matrix_linear_eq_lem_192
  rw [dif_pos hj, if_neg hcs, if_pos IsConvexMeasureExistsPred82]

theorem schemes_curves_eq_lem_1790 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤) (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj)) :
    matrix_linear_eq_lem_192 hres hno T alg j =
      core_arithmetic_prop_lem_28 hres hno T alg j hj
        (mvpolyPolyDef_18 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) ++
          [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)])
        (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb) := by
  unfold matrix_linear_eq_lem_192
  rw [dif_pos hj, if_neg hcs, if_neg IsConvexMeasureExistsPred82, dif_pos hb]

theorem schemes_curves_eq_lem_604 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : IsIdealAbsIdealIffPred2 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (IsConvexMeasureExistsPred82 : idealDef_124 T j hj ≠ ⊤) (hb : ¬ SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj)) :
    matrix_linear_eq_lem_192 hres hno T alg j = idealSchemeDef_2 T.schemesCurvesDef_52 T.ideal T.mult T.boundary := by
  unfold matrix_linear_eq_lem_192
  rw [dif_pos hj, if_neg hcs, if_neg IsConvexMeasureExistsPred82, dif_neg hb]

noncomputable def schemesCurvesDef_330 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) : T.ArtinGaloisNs56 :=
  matrix_linear_eq_lem_192 hres hno T alg j

theorem schemes_curves_eq_lem_54 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    (alg : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) (j : ℕ) :
    schemesCurvesDef_330 hres hno T alg j = matrix_linear_eq_lem_192 hres hno T alg j := rfl

end SchemesCurvesNs70

end SchemesCurvesNs936
