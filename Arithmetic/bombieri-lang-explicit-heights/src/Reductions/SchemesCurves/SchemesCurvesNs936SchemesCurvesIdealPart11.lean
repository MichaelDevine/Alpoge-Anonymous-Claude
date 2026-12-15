import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart31
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_ideal_scheme_lem_226 (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : SchemesCurvesNs646 k p A μ H) :
    SchemesCurvesNs646 k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem schemes_curves_finite_of_scheme_lem_2 {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem schemes_curves_prop_of_ideal_scheme_lem_498 (k : Type u) [h_step_hyp_15118 : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (core_arithmetic_le_lem_4728 : AlgebraicGeometry.LocallyOfFiniteType p)
    (core_arithmetic_le_lem_2850 : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @SchemesCurvesNs646 k h_step_hyp_15118 P p core_arithmetic_le_lem_4728 A μ H) :
    @SchemesCurvesNs646 k h_step_hyp_15118 P p' core_arithmetic_le_lem_2850 A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_38 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : SchemesCurvesNs646 k q A m H) :
    SchemesCurvesNs646 k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : idealIdealDef_2 k (e.hom ≫ q) (A.comap e.hom) m
      = (idealIdealDef_2 k q A m).comap e.hom := by
    rw [schemes_curves_eq_of_ideal_lem_392, schemes_curves_eq_of_ideal_lem_392]
    exact schemes_curves_eq_of_ideal_scheme_lem_64 k q e.hom (m - 1) A
  rw [disjoint_exists_of_ideal_lem] at h
  rw [disjoint_exists_of_ideal_lem]
  intro x
  obtain ⟨U, hU, hxU, h_mem_hyp_3830⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases h_mem_hyp_3830 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_le_hyp_1604, matrix_eq_lem_588⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' IsIdealAbsIdealIffPred2 A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [schemes_curves_eq_of_ideal_scheme_lem_108]
      exact hd
    · rw [schemes_curves_eq_of_ideal_lem_316, htop]
      simp
  · right
    refine ⟨n, SchemesCurvesNs632.convex_measure_le_lem_14 q e c, j, ?_, ?_⟩
    · rw [schemes_curves_eq_of_ideal_lem_316, h_le_hyp_1604, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620]
    · rw [schemes_curves_iff_of_ideal_lem_26] at matrix_eq_lem_588
      rw [schemes_curves_iff_of_ideal_lem_26, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620, hmax, schemes_curves_eq_of_ideal_lem_316]
      exact Scheme.IdealSheafData.comap_mono _ matrix_eq_lem_588

theorem schemes_curves_prop_of_ideal_lem_138 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (S : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @SchemesCurvesNs646 S.base _ S.scheme S.schemesCurvesDef_52 core_arithmetic_eq_lem_15176.val_fld_6262
      S.ideal S.mult H)
    (u : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.schemesCurvesDef_52)] :
    SchemesCurvesNs646 S.base (u.proj t ≫ S.schemesCurvesDef_52) (u.ideal t) S.mult
      (SchemesCurvesNs346.idealAbsDef_30 u H t) := by
  have h_finite_hyp_222 : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.schemesCurvesDef_52) := by
    intro i hi
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (u.schemesCurvesDef_138.schemesCurvesDef_454 i) :=
      SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 core_arithmetic_eq_lem_15176 u.schemesCurvesDef_138 i
        (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hi)
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact schemes_curves_finite_of_scheme_lem_2 polynomial_rings_eq_of_mvpoly_poly_lem_560
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.schemesCurvesDef_52),
        @SchemesCurvesNs646 S.base _ _ (u.proj i ≫ S.schemesCurvesDef_52) inst
          (u.ideal i) S.mult (SchemesCurvesNs346.idealAbsDef_30 u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.schemesCurvesDef_52) := by
          rw [← u.proj_zero]
          exact inst
        refine schemes_curves_prop_of_ideal_scheme_lem_498 S.base hiso inst ?_ (u.matrix_linear_eq_zero_of_mvpoly_poly_lem_48).symm
          (SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_490 u H).symm
          (@schemes_curves_prop_of_ideal_scheme_lem_38 S.base _ _ _ S.schemesCurvesDef_52 core_arithmetic_eq_lem_15176.smooth
            core_arithmetic_eq_lem_15176.val_fld_6262 u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have h_finite_hyp_26 : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.schemesCurvesDef_52) :=
          h_finite_hyp_222 j (le_of_lt hjl)
        have h_finite_hyp_78 : AlgebraicGeometry.LocallyOfFiniteType (u.schemesCurvesDef_138.schemesCurvesDef_454 j) := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432]
          exact h_finite_hyp_26
        have h_finite_hyp_202 : AlgebraicGeometry.LocallyOfFiniteType
            (u.schemesCurvesDef_138.schemesCurvesDef_454 (j + 1)) := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432]
          exact inst
        have hlt : j < u.schemesCurvesDef_138.toSchemesCurvesNs174.length := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]
          exact hjl
        have hadm := schemes_curves_prop_of_ideal_scheme_lem_498 S.base h_finite_hyp_26 h_finite_hyp_78
          (SchemesCurvesDataNs.schemes_curves_eq_lem_432 u j).symm
          (SchemesCurvesDataNs.schemes_curves_eq_lem_2166 u j).symm
          (rfl : SchemesCurvesNs346.idealAbsDef_30 u H j = SchemesCurvesNs346.idealAbsDef_30 u H j)
          (ih (le_of_lt hjl) h_finite_hyp_26)
        have core_arithmetic_exists_lem_630 := @SchemesCurvesNs356.schemes_curves_prop_of_ideal_lem_258 h_eq_hyp_2502 S core_arithmetic_eq_lem_15176 h_step_hyp_30152 u.schemesCurvesDef_138
          j hlt h_finite_hyp_78 h_finite_hyp_202 (SchemesCurvesNs346.idealAbsDef_30 u H j) hadm
        have h_mem_hyp_4022 : idealIdealSchemeDef_4 (u.schemesCurvesDef_138.schemesCurvesDef_78 j) (u.schemesCurvesDef_138.center j)
            (SchemesCurvesNs346.idealAbsDef_30 u H j) = SchemesCurvesNs346.idealAbsDef_30 u H (j + 1) := by
          simp only [SchemesCurvesDataNs.schemes_curves_eq_lem_2978, SchemesCurvesDataNs.schemes_curves_eq_lem_2120,
            SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_266]
          rfl
        exact schemes_curves_prop_of_ideal_scheme_lem_498 S.base h_finite_hyp_202 inst
          (SchemesCurvesDataNs.schemes_curves_eq_lem_432 u (j + 1))
          (SchemesCurvesDataNs.schemes_curves_eq_lem_2166 u (j + 1)) h_mem_hyp_4022 core_arithmetic_exists_lem_630
  exact key t ht (h_finite_hyp_222 t ht)

private theorem schemes_curves_le_of_ideal_scheme_lem_176 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h_step_hyp_26672 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := h_step_hyp_26672
  have det_exists_lem_30 : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq det_exists_lem_30.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq det_exists_lem_30)

theorem schemes_curves_prop_of_ideal_lem_108 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (S : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @SchemesCurvesNs646 S.base _ S.scheme S.schemesCurvesDef_52 core_arithmetic_eq_lem_15176.val_fld_6262
      S.ideal S.mult H)
    (u : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (h0 : SchemesCurvesNs108 (u.proj 0 ≫ S.schemesCurvesDef_52) [SchemesCurvesNs346.idealAbsDef_30 u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    SchemesCurvesNs108 (u.proj t ≫ S.schemesCurvesDef_52)
      (SchemesCurvesNs346.idealAbsDef_30 u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.schemesCurvesDef_52) := by
    intro i hi
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (u.schemesCurvesDef_138.schemesCurvesDef_454 i) :=
      SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 core_arithmetic_eq_lem_15176 u.schemesCurvesDef_138 i
        (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hi)
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432] at polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_322 : ∀ i : ℕ, i < u.length →
      SchemesCurvesNs346.idealAbsDef_30 u H i ≤ u.center i := by
    intro i hi
    have h_step_hyp_60068 : AlgebraicGeometry.Smooth (u.proj i ≫ S.schemesCurvesDef_52) := hsmooth i (le_of_lt hi)
    have h_finite_hyp_80 : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.schemesCurvesDef_52) :=
      schemes_curves_finite_of_scheme_lem_2 h_step_hyp_60068
    have hcz : CharZero S.base := core_arithmetic_eq_lem_15176.charZero
    have hadm := schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502 S core_arithmetic_eq_lem_15176 h_step_hyp_30152 H hH u i (le_of_lt hi)
    have hcos := hadm.supp_subset_of_ideal_lem core_arithmetic_eq_lem_15176.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((SchemesCurvesNs346.idealAbsDef_30 u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.prop_fld_1038 i hi) hcos
    have h_log_supp_subset_hyp : (u.center i).support ≤ (SchemesCurvesNs346.idealAbsDef_30 u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : SchemesCurvesNs346.idealAbsDef_30 u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp h_log_supp_subset_hyp
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have h_step_hyp_42972 : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.schemesCurvesDef_52)) := u.schemes_curves_subset_lem_8 i hi
    have h_step_hyp_26672 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      schemes_curves_prop_of_scheme_lem_194 ((u.center i).subschemeι ≫ (u.proj i ≫ S.schemesCurvesDef_52))
    exact le_trans h1 (schemes_curves_le_of_ideal_scheme_lem_176 (u.center i) h_step_hyp_26672)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have h_le_hyp_950 : j ≤ u.length := le_of_lt hjl
      have h_step_hyp_59128 : AlgebraicGeometry.Smooth (u.proj j ≫ S.schemesCurvesDef_52) := hsmooth j h_le_hyp_950
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.schemesCurvesDef_52) :=
        schemes_curves_finite_of_scheme_lem_2 h_step_hyp_59128
      have h_step_hyp_18930 : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 core_arithmetic_eq_lem_15176 u.schemesCurvesDef_138 (j + 1)
          (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have h_step_hyp_25236 : SchemesCurvesNs108 (u.proj j ≫ S.schemesCurvesDef_52)
          (SchemesCurvesNs346.idealAbsDef_30 u H j :: (u.boundary j).drop S.boundary.length) := ih h_le_hyp_950
      have h_step_hyp_50910 : SchemesCurvesBaseNs2 (u.proj j ≫ S.schemesCurvesDef_52) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have h_step_hyp_31388 := u.schemes_curves_subset_lem j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at h_step_hyp_31388
        exact SchemesCurvesBaseNs2.schemes_curves_prop_of_ideal_lem_250 h_step_hyp_31388
      have hcons : SchemesCurvesBaseNs2 (u.proj j ≫ S.schemesCurvesDef_52) (u.center j)
          (SchemesCurvesNs346.idealAbsDef_30 u H j :: (u.boundary j).drop S.boundary.length) := by
        have h_step_hyp_30618 : AlgebraicGeometry.Smooth (u.schemesCurvesDef_138.schemesCurvesDef_454 j) := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432]
          exact h_step_hyp_59128
        have hlt : j < u.schemesCurvesDef_138.toSchemesCurvesNs174.length := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]
          exact hjl
        have h_step_hyp_952 : SchemesCurvesNs108 (u.schemesCurvesDef_138.schemesCurvesDef_454 j)
            (SchemesCurvesNs346.idealAbsDef_30 u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432]
          exact h_step_hyp_25236
        have h_step_hyp_21842 : SchemesCurvesBaseNs2 (u.schemesCurvesDef_138.schemesCurvesDef_454 j) (u.schemesCurvesDef_138.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432, SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
          exact h_step_hyp_50910
        have h_le_hyp_4160 : SchemesCurvesNs346.idealAbsDef_30 u H j ≤ u.schemesCurvesDef_138.center j := by
          rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2120]
          exact h_eq_hyp_322 j hjl
        have hres := @SchemesCurvesNs356.schemes_curves_prop_of_ideal_lem_222 h_eq_hyp_2502 S u.schemesCurvesDef_138 j hlt h_step_hyp_30618
          (SchemesCurvesNs346.idealAbsDef_30 u H j) ((u.boundary j).drop S.boundary.length)
          h_step_hyp_952 h_step_hyp_21842 h_le_hyp_4160
        rw [SchemesCurvesDataNs.schemes_curves_eq_lem_432, SchemesCurvesDataNs.schemes_curves_eq_lem_2120] at hres
        exact hres
      have supp_coeff_le_of_mvpoly_poly_lem_80 : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (idealIdealSchemeDef_4 (u.map j) (u.center j)) ++
            [idealIdealSchemeDef_24 (u.map j) (u.center j)] :=
        u.schemes_curves_eq_lem_486 hjl S.boundary.length
          (by rw [u.schemes_curves_eq_lem_14 j h_le_hyp_950]; omega)
      rw [supp_coeff_le_of_mvpoly_poly_lem_80, SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_266, u.schemes_curves_eq_lem_1588 j, Category.assoc]
      exact schemes_curves_prop_of_ideal_scheme_lem_320 (u.proj j ≫ S.schemesCurvesDef_52) (u.map j)
        (u.center j) (SchemesCurvesNs346.idealAbsDef_30 u H j)
        ((u.boundary j).drop S.boundary.length) (u.prop_fld_1030 j hjl) h_step_hyp_25236 hcons

end SchemesCurvesNs936

end
