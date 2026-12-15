import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936WittSubspaceNs958
import Reductions.SchemesCurves.SchemesCurvesNs936CardStruct104
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936Closed12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs672

structure WittSubspaceNs958 : Prop where
  val_fld_3338 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J₀,
          ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            SchemesCurvesNs742 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ mvpoly_poly_ideal_eq_lem_2
                    (idealIdealSchemeDef_14 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary)
                    (Finset.image
                      (idealSchemeDef_20 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858) T.boundary) J),
                  ∀ val_fld_48 : ↥X', IsGenericPoint val_fld_48 C' →
                    val_fld_48 ∉ (idealIdealSchemeDef_24 π
                        (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support ∧
                      ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((idealIdealSchemeDef_24 π
                                (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π val_fld_48 = ξ
  val_fld_1358 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
          SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  SchemesCurvesNs172 C' ((idealIdealSchemeDef_4 π Z D).support : Set ↥X') →
                    ∃ (val_fld_48 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({val_fld_48} : Set ↥X') ∧
                        val_fld_48 ∉ (idealIdealSchemeDef_24 π Z).support ∧
                          SchemesCurvesNs172 C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π val_fld_48} : Set ↥T.scheme)

theorem schemes_curves_prop_lem_1242 (h : WittSubspaceNs958.{u}) :
    SchemesCurvesNs100.WittSubspaceNs958.{u} where
  schemes_curves_subset_lem_8 := SchemesCurvesNs620.schemes_curves_subset_lem_8
  schemes_curves_subset_lem := SchemesCurvesNs620.schemes_curves_subset_lem
  val_fld_3872 := _root_.SchemesCurvesNs936.supp_iff_of_ideal_scheme_lem_6
  supp_iff_lem_26 := _root_.SchemesCurvesNs936.supp_iff_lem_26
  val_fld_3338 := h.val_fld_3338
  val_fld_1358 := h.val_fld_1358

theorem schemes_curves_le_lem_122 (h : WittSubspaceNs958.{u})
    (hres : SchemesCurvesNs810.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  SchemesCurvesNs100.schemes_curves_le_lem_122
    (schemes_curves_prop_lem_1242 h) hres n A B hspec

end SchemesCurvesNs672

end SchemesCurvesNs936

end
