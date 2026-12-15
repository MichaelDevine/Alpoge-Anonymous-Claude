import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart39
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves384
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936IrredSubset
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart11
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936IdealMem34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart69
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

structure CardStruct104 : Prop where
  prop_fld_992 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        (mvpoly_poly_ideal_eq_lem_2 T.boundary J).Nonempty → J.card < schemeSchemeDef_8 T.scheme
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
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (idealIdealSchemeDef_4 π Z D).comap U'.ι *
                        (idealIdealSchemeDef_24 π Z).comap U'.ι ^ ε
  supp_iff_lem_26 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
          ∀ (i : Fin T.boundary.length),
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
                  ∀ (val_fld_48 : ↥X'), IsGenericPoint val_fld_48 C' →
                    val_fld_48 ∉ (idealIdealSchemeDef_24 π (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support ∧
                      ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((idealIdealSchemeDef_24 π
                                (idealIdealSchemeDef_28 T.boundary J₀ 𝒞 complex_analytic_eq_lem_858)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π val_fld_48 = ξ
  schemes_curves_prop_lem_1528 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((idealIdealDef_14 T.boundary J).subschemeι ≫ T.schemesCurvesDef_52)
  prop_fld_1662 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        SchemesCurvesNs742 π Z →
          ∀ x' ∉ (idealIdealSchemeDef_24 π Z).support,
            ∀ (A : T.scheme.IdealSheafData), idealIdealDef_62 (A.comap π) x' = idealIdealDef_62 A (π x')
  supp_mem_lem_74 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, idealIdealDef_62 D x = 1

theorem schemes_curves_prop_lem_128 (hR : CardStruct104.{u}) :
    SchemesCurvesNs584.{u} where
  prop_fld_992 := hR.prop_fld_992
  schemes_curves_prop_of_scheme_lem_244 := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 complex_analytic_eq_lem_858
    exact SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_244 T hT Y k' q g hT' J 𝒞 h𝒞 complex_analytic_eq_lem_858
  schemes_curves_subset_lem_8 := hR.schemes_curves_subset_lem_8
  schemes_curves_subset_lem := hR.schemes_curves_subset_lem
  prop_fld_746 := by
    intro T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858
    exact SchemesCurvesNs936.supp_eq_lem_42 T hT J 𝒞 h𝒞 complex_analytic_eq_lem_858
  val_fld_3872 := hR.val_fld_3872
  schemes_curves_exists_of_scheme_lem_30 := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact SchemesCurvesNs936.schemes_curves_exists_of_scheme_lem_30 T hT Y k' q g hT' J C' hC'
  schemes_curves_exists_of_scheme_lem_32 := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact SchemesCurvesNs936.schemes_curves_exists_of_scheme_lem_32 T hT Y k' q g hT' J C hC y hy
  prop_fld_938 := by
    intro T hT Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.schemeDef_92 Y T.base q h).CoreArithmeticModelNs := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1014]
      exact hV
    have e : schemeDef_28 T Y T.base q h = schemeDef_286 T Y q h := by
      funext j
      apply Fin.ext
      rw [schemes_curves_eq_of_scheme_lem_576, schemes_curves_eq_of_scheme_lem_1128]
    have hC'' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y T.base q h).boundary
        (Finset.image (schemeDef_28 T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact SchemesCurvesNs936.schemes_curves_exists_of_scheme_lem_30 T hT Y T.base q h hV' J C' hC''
  prop_fld_848 := by
    intro T hT Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.schemeDef_92 Y T.base q h).CoreArithmeticModelNs := by
      rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1014]
      exact hV
    have e : schemeDef_28 T Y T.base q h = schemeDef_286 T Y q h := by
      funext j
      apply Fin.ext
      rw [schemes_curves_eq_of_scheme_lem_576, schemes_curves_eq_of_scheme_lem_1128]
    obtain ⟨C', h_step_hyp_10680, h_mem_hyp_3912, hgen⟩ :=
      SchemesCurvesNs936.schemes_curves_exists_of_scheme_lem_32 T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, h_mem_hyp_3912, hgen⟩
    rw [← e]
    exact h_step_hyp_10680
  disjoint_ne_lem := by
    intro T hT J C hC C' hC' coeff_ne_zero_of_val_lem
    exact SchemesCurvesNs936.disjoint_prop_lem_8 T J (hR.schemes_curves_prop_lem_1528 T hT J) C C' hC hC' coeff_ne_zero_of_val_lem
  schemes_curves_finite_lem_22 := by
    intro T hT J
    exact SchemesCurvesNs936.schemes_curves_finite_lem_22 T hT J
  supp_iff_lem_26 := hR.supp_iff_lem_26
  val_fld_3338 := hR.val_fld_3338
  prop_fld_70 := by
    intro T hT s i hi
    have h := SchemesCurvesNs932.schemes_curves_le_lem_130 SchemesCurvesNs936.abs_lt_lem_302 hT s i hi
    rwa [SchemesCurvesNs932.schemes_curves_eq_lem_1960] at h
  schemes_curves_prop_lem_1528 := hR.schemes_curves_prop_lem_1528
  prop_fld_2056 := by
    intro T hT s i hi
    exact SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 SchemesCurvesNs936.ideal_scheme_eq_lem_54 hT s i hi
  prop_fld_1904 := by
    intro T hT I hI
    exact SchemesCurvesNs936.schemes_curves_le_of_ideal_lem_66 T hT I hI
  prop_fld_1662 := hR.prop_fld_1662
  supp_mem_lem_74 := hR.supp_mem_lem_74
  prop_fld_602 := by
    intro T hT J 𝒞 h𝒞
    exact SchemesCurvesNs936.schemes_curves_prop_lem_566 T hT J (hR.schemes_curves_prop_lem_1528 T hT J) 𝒞 h𝒞
  prop_fld_1714 := by
    intro T hT E' hE
    apply SchemesCurvesNs932.schemes_curves_eq_lem_3484 <;> assumption

structure SchemesCurvesNs844 : Prop where
  prop_fld_1864 :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52) →
          SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), SchemesCurvesNs742 π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, idealIdealDef_62 J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    idealIdealSchemeDef_24 π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (idealIdealSchemeDef_24 π Z).support, idealIdealDef_62 J' x' ≤ (c : ℕ∞)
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

theorem schemes_curves_prop_lem_1538 (hR : SchemesCurvesNs844.{u}) : SchemesCurvesNs656.{u} where
  supp_mem_lem_6 := SchemesCurvesNs936.supp_mem_lem_6
  prop_fld_780 := by
    intro T hT Z h_step_hyp_16578 h_step_hyp_36678 X' π hπ J c h_step_hyp_30152 J' matrix_linear_mem_lem_1702 C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.schemes_curves_eq_lem_40
    have := SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_236 π Z hπ
    refine SchemesCurvesNs936.schemes_curves_prop_of_ideal_supp_lem_80 T.schemesCurvesDef_52 Z T.boundary h_step_hyp_36678 π hπ
      J c h_step_hyp_30152 J' matrix_linear_mem_lem_1702 C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  prop_fld_424 := by
    intro T hT L hL h_step_hyp_58444 f I y
    have := hT.charZero
    have := hT.smooth
    exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_852 T.schemesCurvesDef_52 (CommRingCat.ofHom f) I y
  prop_fld_1864 := hR.prop_fld_1864
  prop_fld_1248 := by
    intro T hT L hL h_step_hyp_58444 f hV M N hs
    exact SchemesCurvesNs936.ideal_eq_lem_294
      (CategoryTheory.Limits.pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f)) hs
  prop_fld_970 := by
    intro T hT Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq hV M N hs
    exact SchemesCurvesNs936.ideal_eq_lem_170 h hs
  prop_fld_1374 := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.val_fld_6262
    have := hT.quasiCompact
    have := hT.schemes_curves_eq_lem_40
    exact SchemesCurvesNs936.ideal_prop_lem_16 T.schemesCurvesDef_52 T.boundary hT.val_fld_1686 T.ideal
      hT.val_fld_2740
  prop_fld_678 := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.val_fld_6262
    have := hT.quasiCompact
    have := hT.schemes_curves_eq_lem_40
    exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_lem_512 T.schemesCurvesDef_52 T.boundary hT.val_fld_1686
      hT.val_fld_2740 hs hs'
  val_fld_1358 := hR.val_fld_1358
  val_fld_4510 := schemes_curves_prop_lem_128 hR.monomial

theorem schemes_curves_le_lem_354 (hR : SchemesCurvesNs844.{u})
    (hres : SchemesCurvesNs810.{u}) (n : ℕ) (A B : SchemesCurvesNs54.{u})
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) :
    SchemesCurvesNs734 (fun d => d ≤ n) ((schemesCurvesDef_550 hres).coreArithmeticDef_2910 A) A :=
  SchemesCurvesNs158.schemes_curves_le_lem_122 (schemes_curves_prop_lem_1538 hR) hres n A B hspec

end SchemesCurvesNs936

end
