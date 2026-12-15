import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqClosed
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_scheme_le_lem_8 (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def idealIdealSchemeDef_2 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (PolynomialRingsNs498 : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) PolynomialRingsNs498
    (fun n ih => idealIdealSchemeDef_4 (d.map n) (d.center n) ih) t

private theorem schemes_curves_eq_of_ideal_scheme_lem_572 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (PolynomialRingsNs498 : (d.obj 0).IdealSheafData) (t : ℕ) :
    idealIdealSchemeDef_2 d PolynomialRingsNs498 (t + 1) =
      idealIdealSchemeDef_4 (d.map t) (d.center t) (idealIdealSchemeDef_2 d PolynomialRingsNs498 t) := rfl

private theorem schemes_curves_le_of_ideal_scheme_lem_116 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesNs590 p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.prop_fld_34 n (by omega)]
      simp
    omega

private theorem schemes_curves_eq_of_ideal_scheme_lem_476 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesNs590 p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1026 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesNs590 p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      idealIdealSchemeDef_4 (S.schemesCurvesDef_78 n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.prop_fld_34 n hn
  have hlen : j < (List.map (idealIdealSchemeDef_4 (S.schemesCurvesDef_78 n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem schemes_curves_eq_lem_464 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * SchemesCurvesNs70.idealDef_6 T j hj = T.ideal := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := ideal_eq_lem_96 T hV j hj
  have hex : idealIdealSchemeDef_24 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
      = SchemesCurvesNs70.idealDef_124 T j hj := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, idealIdealSchemeDef_24 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact matrix_eq_zero_lem_168
  have h2 := schemes_curves_eq_of_ideal_scheme_lem_1084 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (idealIdealSchemeDef_24 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold SchemesCurvesNs70.idealDef_6
  rw [hex, hA]
  exact h2

theorem supp_eq_of_ideal_closed_lem_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(idealSchemeIdealDef_14 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  supp_eq_of_ideal_closed_lem ι Z

namespace SchemesCurvesNs416

theorem supp_eq_of_ideal_scheme_lem_30 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(idealIdealSchemeDef_32 d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_10]
      exact d.isoZero.hom_inv_id
    rw [schemes_curves_eq_of_ideal_scheme_lem_416, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]
    ext x
    rw [schemes_curves_eq_of_ideal_scheme_lem_502]
    have hmem : x ∈ (↑((idealIdealSchemeDef_32 d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(idealIdealSchemeDef_32 d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end SchemesCurvesNs416

namespace SchemesCurvesNs70

theorem disjoint_supp_prop_lem_2 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((idealDef_6 T j hj).support : Set ↥T.scheme)
      ((idealDef_124 T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h_eq_hyp_322 := schemes_curves_eq_lem_464 T hV j hj
  have ha : 1 ≤ idealIdealDef_62 (idealDef_124 T j hj) x :=
    (supp_iff_of_ideal_lem_12 _ _).2 hx2
  have h_ne_zero_hyp_1932 : 1 ≤ idealIdealDef_62 (idealDef_6 T j hj) x :=
    (supp_iff_of_ideal_lem_12 _ _).2 hx1
  have h3 : idealIdealDef_62 T.ideal x
      = (T.mult : ℕ∞) * idealIdealDef_62 (idealDef_124 T j hj) x
        + idealIdealDef_62 (idealDef_6 T j hj) x := by
    rw [← h_eq_hyp_322, schemes_curves_eq_of_ideal_scheme_lem_602 T.base T.schemesCurvesDef_52, schemes_curves_eq_of_ideal_scheme_lem_968 T.base T.schemesCurvesDef_52]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * idealIdealDef_62 (idealDef_124 T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * idealIdealDef_62 (idealDef_124 T j hj) x := by gcongr
  have h_card_le_hyp_212 : (T.mult : ℕ∞) + 1 ≤ idealIdealDef_62 T.ideal x := by
    rw [h3]
    exact add_le_add hm h_ne_zero_hyp_1932
  exact ideal_scheme_le_lem_8 T.mult (le_trans h_card_le_hyp_212 (h_step_hyp_30152 x))

private theorem schemes_curves_eq_lem_3254 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (schemes_curves_eq_of_closed_supp_lem_10 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr)

private theorem schemes_curves_eq_of_ideal_lem_504 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (schemes_curves_eq_of_closed_supp_lem_10 (T.boundary.get ⟨j, hj⟩).subschemeι
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr)

private theorem schemes_curves_eq_of_ideal_lem_150 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.schemesCurvesDef_52 = T.schemesCurvesDef_52 := by
  have h1 : (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (SchemesCurvesNs430.schemes_curves_eq_lem_10 _).trans (schemes_curves_eq_lem_3254 hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.schemesCurvesDef_52

private theorem schemes_curves_eq_of_ideal_lem_242 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (idealDef_18 T j hj I₀ E₀).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (n : ℕ) :
    (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (idealDef_220 hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [schemes_curves_eq_of_ideal_lem_504 hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((idealDef_220 hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem schemes_curves_prop_lem_476 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).length = s.length + 1 := by
  have h1 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_1514,
      schemes_curves_eq_of_ideal_lem_212 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr]
  exact h1

private theorem schemes_curves_prop_lem_872 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 n =
      (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).map n :=
  SchemesCurvesDataNs.schemes_curves_eq_lem_2978
    ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealSchemeDef_92
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782) n

private theorem schemes_curves_prop_lem_458 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).center n =
      (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).center n :=
  SchemesCurvesDataNs.schemes_curves_eq_lem_2120
    ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealSchemeDef_92
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782) n

private theorem schemes_curves_prop_lem_348 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 0 = 𝟙 T.scheme := by
  rw [schemes_curves_prop_lem_872 hres hno T j hj hb s hpr artin_galois_eq_lem_782 0, SchemesCurvesNs430.schemes_curves_eq_lem_4080]
  exact schemes_curves_eq_lem_3254 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr

private theorem schemes_curves_prop_lem_1526 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_78 (n + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).map n :=
  (schemes_curves_prop_lem_872 hres hno T j hj hb s hpr artin_galois_eq_lem_782 (n + 1)).trans
    (SchemesCurvesNs430.schemes_curves_eq_lem_2086 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr) n)

private theorem schemes_curves_prop_lem_120 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).center 0 = idealDef_124 T j hj :=
  (schemes_curves_prop_lem_458 hres hno T j hj hb s hpr artin_galois_eq_lem_782 0).trans
    (SchemesCurvesNs430.schemes_curves_eq_lem_108 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr))

private theorem schemes_curves_prop_lem_1184 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).center (n + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).center n :=
  (schemes_curves_prop_lem_458 hres hno T j hj hb s hpr artin_galois_eq_lem_782 (n + 1)).trans
    (SchemesCurvesNs430.scheme_eq_lem_2 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr) n)

private theorem schemes_curves_prop_lem_1624 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (SchemesCurvesNs430.schemes_curves_eq_lem_3612 (idealDef_124 T j hj) hb
    (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr))

private theorem schemes_curves_prop_lem_96 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (n : ℕ) :
    (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 (n + 1) =
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj n ≫
        T.schemesCurvesDef_52 := by
  have h1 := SchemesCurvesDataNs.schemes_curves_eq_lem_432
    ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealSchemeDef_92
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary artin_galois_eq_lem_782) (n + 1)
  have h2 := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_726 (idealDef_124 T j hj) hb
    (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.schemesCurvesDef_52) h2)

private theorem schemes_curves_prop_lem_666 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := schemes_curves_prop_lem_636 hres hno T j hj hb s hpr artin_galois_eq_lem_782
  rw [schemes_curves_prop_lem_1624 hres hno T j hj hb s hpr artin_galois_eq_lem_782,
    schemes_curves_prop_lem_348 hres hno T j hj hb s hpr artin_galois_eq_lem_782] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem schemes_curves_prop_lem_1532 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary i).length) :
    IsIdealSchemePropPred2 ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 i)
      (((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary i).get ⟨j, h⟩) := by
  have h_step_hyp_914 : (T.artinGaloisDef_40 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) i).CoreArithmeticModelNs :=
    SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 ideal_scheme_eq_lem_54 hV
      (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) i
      (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega)
  have h2 : j < (T.artinGaloisDef_40 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) i).boundary.length := by
    rw [SchemesCurvesNs932.schemes_curves_eq_lem_776]
    exact h
  have h3 := schemes_curves_prop_lem_1380
    (T.artinGaloisDef_40 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) i) h_step_hyp_914 j h2
  rw [SchemesCurvesNs932.schemes_curves_eq_lem_1128] at h3
  exact h3

private theorem schemes_curves_prop_lem_376
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary (n + 1)).length,
        ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary (n + 1)).get ⟨j, h⟩ =
          idealIdealSchemeDef_2
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
            (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have h_step_hyp_21172 : j < ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary 0).length :=
      lt_of_lt_of_le hj
        (schemes_curves_le_of_ideal_scheme_lem_116 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) 0 (Nat.zero_le _))
    rw [schemes_curves_eq_of_ideal_scheme_lem_1026 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) j 0
        (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega) h_step_hyp_21172 h,
      schemes_curves_eq_of_ideal_scheme_lem_476 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) j hj h_step_hyp_21172,
      schemes_curves_prop_lem_1624 hres hno T j hj hb s hpr artin_galois_eq_lem_782,
      schemes_curves_prop_lem_348 hres hno T j hj hb s hpr artin_galois_eq_lem_782,
      schemes_curves_prop_lem_120 hres hno T j hj hb s hpr artin_galois_eq_lem_782]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (schemes_curves_le_of_ideal_scheme_lem_116 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) (n + 1)
        (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega))
    rw [schemes_curves_eq_of_ideal_scheme_lem_1026 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) j (n + 1)
        (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega) hn1 h,
      ih (by omega) hn1,
      schemes_curves_prop_lem_1526 hres hno T j hj hb s hpr artin_galois_eq_lem_782 n,
      schemes_curves_prop_lem_1184 hres hno T j hj hb s hpr artin_galois_eq_lem_782 n]
    rfl

private theorem supp_mem_lem_76 (T : SchemesCurvesNs932.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56) :
    ∀ n, n ≤ s.length → ∀ y : ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj n),
      y ∈ (↑((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n).support :
          Set ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj n)) →
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj n y ∈
        (↑(schemesCurvesDef_400 T j hj).ideal.support : Set ↥(schemesCurvesDef_400 T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal 0
        = (schemesCurvesDef_400 T j hj).ideal.comap (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).isoZero.hom :=
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).matrix_linear_eq_zero_of_mvpoly_poly_lem_48
    rw [h1] at hy
    have h2 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).isoZero.hom y ∈
        (↑(schemesCurvesDef_400 T j hj).ideal.support : Set ↥(schemesCurvesDef_400 T j hj).scheme) :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hy
    have h3 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj 0
        = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).isoZero.hom :=
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).length := by
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]
      omega
    have h2 := (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).prop_fld_1732 n hn'
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal (n + 1)) y :=
      (supp_iff_of_ideal_lem_12 _ _).2 hy
    have h5 : idealIdealDef_62 (idealIdealSchemeDef_24 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n)
            ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).center n) ^ (schemesCurvesDef_400 T j hj).mult) y
          + idealIdealDef_62 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal (n + 1)) y
        ≤ idealIdealDef_62 (idealIdealSchemeDef_24 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n)
            ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).center n) ^ (schemesCurvesDef_400 T j hj).mult
            * (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal (n + 1)) y := by
      apply schemes_curves_le_of_ideal_lem_152
    rw [h2] at h5
    have core_arithmetic_eq_lem_23628 : (1 : ℕ∞) ≤ idealIdealDef_62 (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n).comap
        ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n).comap
        ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n)).support :
          Set ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj (n + 1))) :=
      (supp_iff_of_ideal_lem_12 _ _).1 core_arithmetic_eq_lem_23628
    have h_dvd_hyp_98 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n y ∈
        (↑((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n).support :
          Set ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj n)) :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h7
    have h_eq_hyp_32 := ih (by omega) _ h_dvd_hyp_98
    have h_step_hyp_48100 : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj (n + 1)
        = (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).map n ≫ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj n :=
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).schemes_curves_eq_lem_1588 n
    rw [h_step_hyp_48100]
    exact h_eq_hyp_32

private theorem schemes_curves_prop_lem_1468
    (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (polynomial_rings_le_of_mvpoly_poly_lem_152 : (schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (hcomp : ∀ t ≤ s.length,
      idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t =
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr).center n).support :
        Set ↥((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).obj n))
      (↑(SchemesCurvesNs416.idealIdealSchemeDef_32
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
          (idealDef_124 T j hj) n).support :
        Set ↥((idealDef_220 hres hno T j hj (idealDef_6 T j hj)
          (idealDef_294 T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [supp_prop_of_ideal_lem_10 hres hno T j hj (idealDef_6 T j hj)
    (idealDef_294 T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]
    exact hn
  have h_eq_hyp_1654 := (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).prop_fld_1038 n hn' hz
  rw [schemes_curves_iff_of_ideal_lem_38] at h_eq_hyp_1654
  have hz2 : (1 : ℕ∞) ≤ idealIdealDef_62 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n) z :=
    le_trans (by exact_mod_cast polynomial_rings_le_of_mvpoly_poly_lem_152.one_le_mult) h_eq_hyp_1654
  have hzs : z ∈ (↑((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).ideal n).support :
      Set ↥((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).obj n)) :=
    (supp_iff_of_ideal_lem_12 _ _).1 hz2
  have hw1 := supp_mem_lem_76 T j hj s n (le_of_lt hn) z hzs
  have core_arithmetic_exists_lem_718 : (T.boundary.get ⟨j, hj⟩).subschemeι ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj n z)
      ∈ (↑(idealDef_6 T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hw1
  have hsupp := SchemesCurvesNs416.supp_eq_of_ideal_scheme_lem_30
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
      (idealDef_124 T j hj) n
  rw [schemes_curves_eq_of_ideal_lem_242 hres hno T j hj (idealDef_6 T j hj)
    (idealDef_294 T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(idealDef_80 hres hno T j hj (idealDef_6 T j hj)
        (idealDef_294 T j hj) s hpr n ≫
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj n) ⁻¹'
      (↑(idealDef_124 T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (disjoint_supp_prop_lem_2 T hV h_step_hyp_30152 j hj)) core_arithmetic_exists_lem_718 hz'

theorem schemes_curves_prop_lem_232 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) (h_step_hyp_34868 : IsIdealSuppSchemeEqPred.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : (schemesCurvesDef_400 T j hj).CoreArithmeticModelNs)
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
        (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
      T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t ≫
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t =
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      IsIdealSchemePropPred2 ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).schemesCurvesDef_454 (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (idealDef_220 hres hno T j hj (idealDef_6 T j hj)
      (idealDef_294 T j hj) s hpr).length :=
    le_of_eq (schemes_curves_eq_of_ideal_lem_212 hres hno T j hj (idealDef_6 T j hj)
      (idealDef_294 T j hj) s hpr).symm
  have h_step_hyp_18930 : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).obj t) := by
    intro t h_ne_hyp_304
    have : AlgebraicGeometry.IsNoetherian
        ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).obj t) :=
      schemes_curves_prop_of_closed_supp_lem_2 (T.boundary.get ⟨j, hj⟩).subschemeι
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr t
        (le_of_le_of_eq h_ne_hyp_304 (SchemesCurvesDataNs.schemes_curves_eq_lem_2732 s).symm)
    infer_instance
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).proj t ≫
        T.schemesCurvesDef_52) := by
    intro t h_ne_hyp_304
    have h1 := SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hV
      (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) (t + 1)
      (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega)
    rw [schemes_curves_prop_lem_96 hres hno T j hj hb s hpr artin_galois_eq_lem_782 t] at h1
    exact h1
  intro t ht
  rw [schemes_curves_prop_lem_96 hres hno T j hj hb s hpr artin_galois_eq_lem_782 t]
  refine SchemesCurvesNs416.schemes_curves_prop_of_ideal_disjoint_lem_6 T.schemesCurvesDef_52
    (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
    s.length hL h_step_hyp_18930 polynomial_rings_eq_of_mvpoly_poly_lem_560
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr n))
    (idealIdealSchemeDef_2
      (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
      (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (idealDef_124 T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [schemes_curves_prop_lem_666 hres hno T j hj hb s hpr artin_galois_eq_lem_782]
    exact (SchemesCurvesNs968.schemes_curves_eq_lem_2698 T hV j hj).symm
  · exact SchemesCurvesNs968.disjoint_supp_prop_lem T hV j hj
  · intro n hn
    exact schemes_curves_eq_of_closed_supp_lem (T.boundary.get ⟨j, hj⟩).subschemeι
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430 hres hno hpr n
      (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]; exact hn)
  · intro n _
    exact schemes_curves_eq_of_ideal_scheme_lem_572 _ _ n
  · rw [schemes_curves_eq_of_ideal_lem_150 hres hno T j hj (idealDef_6 T j hj)
      (idealDef_294 T j hj) s hpr]
    exact SchemesCurvesNs968.schemes_curves_prop_lem_834 T hV j hj
  · intro n hn
    have hlt : j < ((schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (schemes_curves_le_of_ideal_scheme_lem_116 (schemesCurvesDef_122 hres hno T j hj hb s hpr artin_galois_eq_lem_782) (n + 1)
        (by rw [schemes_curves_prop_lem_476 hres hno T j hj hb s hpr artin_galois_eq_lem_782]; omega))
    have h1 := schemes_curves_prop_lem_1532 hres hno T hV j hj hb s hpr artin_galois_eq_lem_782 (n + 1)
      (by omega) hlt
    rw [schemes_curves_prop_lem_376 hres hno T j hj hb s hpr artin_galois_eq_lem_782 n hn hlt,
      schemes_curves_prop_lem_96 hres hno T j hj hb s hpr artin_galois_eq_lem_782 n] at h1
    exact h1
  · intro n hn
    exact schemes_curves_prop_lem_1468 hres hno T hV h_step_hyp_30152 j hj
      polynomial_rings_le_of_mvpoly_poly_lem_152 s hpr hcomp n hn

end SchemesCurvesNs70

end SchemesCurvesNs936

end
