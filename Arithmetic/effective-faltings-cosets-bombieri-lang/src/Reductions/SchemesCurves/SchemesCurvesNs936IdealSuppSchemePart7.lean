import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIffPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936CardStruct104
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem ideal_supp_scheme_mem_lem :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
          SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, idealIdealDef_62 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    idealIdealSchemeDef_24 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (idealIdealSchemeDef_24 π Z).support, idealIdealDef_62 J' x' ≤ (c : ℕ∞) := by
  intro T hT Z h_step_hyp_16578 h_step_hyp_36678 X' π hπ J c matrix_eq_zero_lem_168 J' hJ' x' hx'
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  have hN : AlgebraicGeometry.IsNoetherian T.scheme := hT.schemes_curves_eq_lem_40
  have h_step_hyp_54414 : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have h_step_hyp_12734 : AlgebraicGeometry.IsLocallyNoetherian X' :=
    schemes_curves_prop_of_ideal_scheme_lem_236 π Z hπ
  have hsub : (Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 J c := by
    intro x hx
    exact (schemes_curves_iff_of_ideal_lem_38 J c x).2 (matrix_eq_zero_lem_168 x hx).ge
  have hI : J ≤ Z ^ c :=
    schemes_curves_le_of_ideal_supp_lem_8 T.schemesCurvesDef_52 Z J T.boundary h_step_hyp_36678 c hsub
  have h_step_hyp_41564 : J' = idealIdealDef_22 π Z J c hπ hI :=
    schemes_curves_eq_of_ideal_lem_38 π Z J c hπ hI J' hJ'
  rw [h_step_hyp_41564]
  refine schemes_curves_le_of_ideal_scheme_lem_62 T.base T.schemesCurvesDef_52 π Z T.boundary
    h_step_hyp_36678 hπ J c hI x' ?_
  have h1 : π x' ∈ (Z.support : Set ↥T.scheme) :=
    AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1
      (by rw [← schemes_curves_eq_of_ideal_scheme_lem_404 π Z]; exact hx')
  exact le_of_eq (matrix_eq_zero_lem_168 _ h1)

structure SuppIdealSchemeStruct : Prop where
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
  monomial : CardStruct104.{u}

theorem SchemesCurvesNs844.schemes_curves_prop_lem_786 (h : SuppIdealSchemeStruct.{u}) :
    SchemesCurvesNs844.{u} where
  prop_fld_1864 := ideal_supp_scheme_mem_lem
  val_fld_1358 := h.val_fld_1358
  monomial := h.monomial

theorem schemes_curves_le_lem_154
    (h : SuppIdealSchemeStruct.{u}) (hres : SchemesCurvesNs810.{u})
    (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  schemes_curves_le_lem_354
    (SchemesCurvesNs844.schemes_curves_prop_lem_786 h) hres n A B hspec

end SchemesCurvesNs936

end
