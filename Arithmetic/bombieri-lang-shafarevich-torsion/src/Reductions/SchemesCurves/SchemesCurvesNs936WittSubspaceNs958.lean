import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves384
import Reductions.SchemesCurves.SchemesCurvesNs936CardStruct104
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLt
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs204

structure WittSubspaceNs958 : Prop where
  schemes_curves_subset_lem_8 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).subschemeι ≫ T.schemesCurvesDef_52)
  schemes_curves_subset_lem :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          ∀ (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858) T.boundary
  val_fld_3872 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
          SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (idealIdealSchemeDef_4 π Z D).comap U'.ι *
                          (idealIdealSchemeDef_24 π Z).comap U'.ι ^ ε
  supp_iff_lem_26 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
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

theorem schemes_curves_prop_lem_1022 (h : WittSubspaceNs958.{u}) : CardStruct104.{u} where
  prop_fld_992 := SchemesCurvesNs362.card_lt_lem_24
  schemes_curves_subset_lem_8 := h.schemes_curves_subset_lem_8
  schemes_curves_subset_lem := h.schemes_curves_subset_lem
  val_fld_3872 := h.val_fld_3872
  supp_iff_lem_26 := h.supp_iff_lem_26
  val_fld_3338 := h.val_fld_3338
  schemes_curves_prop_lem_1528 := SchemesCurvesNs164.schemes_curves_prop_lem_1528
  prop_fld_1662 := fun T hT X' π Z hπ x' hx' A =>
    schemes_curves_eq_of_ideal_supp_lem_22 T hT Z X' π hπ x' hx' A
  supp_mem_lem_74 := SchemesCurvesNs164.supp_mem_lem_74

end SchemesCurvesNs204

namespace SchemesCurvesNs100

structure WittSubspaceNs958 : Prop extends SchemesCurvesNs204.WittSubspaceNs958.{u} where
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

theorem schemes_curves_prop_lem_1438 (h : WittSubspaceNs958.{u}) : SuppIdealSchemeStruct.{u} where
  val_fld_1358 := h.val_fld_1358
  monomial := SchemesCurvesNs204.schemes_curves_prop_lem_1022 h.toWittSubspaceNs958

theorem schemes_curves_le_lem_122 (h : WittSubspaceNs958.{u})
    (hres : SchemesCurvesNs810.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  schemes_curves_le_lem_154
    (schemes_curves_prop_lem_1438 h) hres n A B hspec

end SchemesCurvesNs100

end SchemesCurvesNs936
