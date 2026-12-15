import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart43
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

theorem supp_scheme_eq_of_ideal_closed_lem
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : IsIdealAbsIdealIffPred2 (J.comap ι) m = ∅) :
    IsIdealAbsIdealIffPred2 J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx det_exists_lem_30
  have polynomial_rings_eq_lem_148 : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at det_exists_lem_30
    exact det_exists_lem_30
  rw [polynomial_rings_eq_lem_148.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ idealIdealDef_62 J x := hx
  have h3 : (m : ℕ∞) ≤ idealIdealDef_62 (J.comap ι) y := by
    refine le_trans ?_ (schemes_curves_le_of_ideal_scheme_lem_180 ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ IsIdealAbsIdealIffPred2 (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem schemes_curves_prop_of_ideal_lem_310
    (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (log_height_le_lem_26 : ∀ i < s.length,
      ∃ B : ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).obj
          (i + 1)).IdealSheafData,
        idealIdealSchemeDef_24
            ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).map i)
            ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).center i) ^ T.mult *
            B =
          (((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
              (idealDef_126 T) T.mult i).comap
            ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).map i)))
    (hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsIdealAbsIdealIffPred2
          ((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr
                s.length)).support :
          Set ↥((idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).obj s.length)) =
      ∅ := by
  have coreArithmeticDef_2274 : idealDef_126 T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := schemes_curves_exists_of_ideal_lem_26 hres hno T j hj (idealDef_126 T) (idealDef_74 T)
    s hpr s.length le_rfl log_height_le_lem_26
  have h_eq_hyp_5294 :
      (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
          T.ideal T.mult s.length =
        (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
          (idealDef_126 T) T.mult s.length :=
    congrArg
      (fun I => (idealDef_220 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr).idealAbsDef_8
        I T.mult s.length) coreArithmeticDef_2274.symm
  refine supp_scheme_eq_of_ideal_closed_lem
    (idealDef_80 hres hno T j hj (idealDef_126 T) (idealDef_74 T) s hpr s.length) _ T.mult ?_
  rw [h_eq_hyp_5294, hcomap]
  exact hempty

theorem schemes_curves_prop_lem_1484
    (hres : SchemesCurvesNs810.{u}) (hno : IsIdealSchemeEqPred10.{u})
    (T : SchemesCurvesNs932.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : SchemesCurvesNs742 (CategoryStruct.id T.scheme) (idealDef_124 T j hj))
    (s : (schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
    (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred)
    (log_height_le_lem_26 : ∀ i < s.length,
      ∃ B : ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        idealIdealSchemeDef_24
            ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).map i)
            ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).center i) ^
              T.mult * B =
          (((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).idealAbsDef_8
              (idealDef_6 T j hj) T.mult i).comap
            ((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).map i)))
    (matrix_linear_le_lem_796 :
      (SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
            (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)).idealAbsDef_8
          T.ideal T.mult 1 =
        (idealDef_6 T j hj).comap
          (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).isoZero.hom)
    (hempty : IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = ∅) :
    IsIdealAbsIdealIffPred2
          ((SchemesCurvesNs430.idealSchemeDef_78 (idealDef_124 T j hj) hb
                (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s
                  hpr)).idealAbsDef_8
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr
                s.length)).support :
          Set ↥((idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_854 (idealDef_124 T j hj) hb
    (idealDef_220 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr)
    T.ideal (idealDef_6 T j hj) T.mult matrix_linear_le_lem_796 s.length
  have h2 := schemes_curves_exists_of_ideal_lem_26 hres hno T j hj (idealDef_6 T j hj)
    (idealDef_294 T j hj) s hpr s.length le_rfl log_height_le_lem_26
  refine supp_scheme_eq_of_ideal_closed_lem
    (idealDef_80 hres hno T j hj (idealDef_6 T j hj) (idealDef_294 T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end SchemesCurvesNs70

end SchemesCurvesNs936
