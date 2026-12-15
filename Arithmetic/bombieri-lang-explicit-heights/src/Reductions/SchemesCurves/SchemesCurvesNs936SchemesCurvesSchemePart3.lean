import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinitePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SuppMemIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_scheme_lem_294 (E : SchemesCurvesNs868.{u}) (C : SchemeSchemeStruct.{u})
    (hinv : E.SchemeStruct84) (h_step_hyp_1320 : E.SchemeStruct2)
    (h_step_hyp_2004 : E.SchemeStruct26)
    (hS : ClosedSchemeStruct6.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (h_step_hyp_59650 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q [])
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934) :
    SchemesCurvesNs566 u (E k V polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934)) (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) := by
  obtain ⟨V'', h_step_hyp_21826, c, h_step_hyp_30328, h_step_hyp_18778, h_step_hyp_16242, h_step_hyp_57916, h_step_hyp_32082, h_step_hyp_30180, h_step_hyp_23182,
      ⟨G', f, h_step_hyp_25840, h_step_hyp_28516, hfcomp, h_step_hyp_59724⟩, ⟨H', g, h_step_hyp_6918, h_eq_hyp_1360, h_step_hyp_26814, h_step_hyp_14546⟩⟩ :=
    schemes_curves_prop_of_scheme_lem_434 hS polynomial_rings_eq_of_mvpoly_poly_lem_560 k (fun A q hq => h_step_hyp_59650 k A q hq)
      Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492) (C.val_exists_of_deriv_coeff_lem k Y polynomial_rings_eq_lem_6492) (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934) (C.val_exists_of_deriv_coeff_lem k V polynomial_rings_eq_lem_934) u r hu
  have := h_step_hyp_30328
  have := h_step_hyp_18778
  have := h_step_hyp_16242
  have := h_step_hyp_57916
  have := h_step_hyp_32082
  have := h_step_hyp_30180
  have := h_step_hyp_28516
  have := h_eq_hyp_1360
  have : AlgebraicGeometry.Smooth u := AlgebraicGeometry.SmoothOfRelativeDimension.smooth r u
  have : AlgebraicGeometry.Flat u := inferInstance
  have : AlgebraicGeometry.Flat c := inferInstance
  have s1 : SchemesCurvesNs566 (c ≫ u) (E k V'' h_step_hyp_21826 G') (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) :=
    h_step_hyp_1320 k Y V'' polynomial_rings_eq_lem_6492 h_step_hyp_21826 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492) G' f (c ≫ u) hfcomp h_step_hyp_59724
  have s2 : SchemesCurvesNs566 c (E k V'' h_step_hyp_21826 H') (E k V polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934)) :=
    h_step_hyp_1320 k V V'' polynomial_rings_eq_lem_934 h_step_hyp_21826 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934) H' g c h_step_hyp_26814 h_step_hyp_14546
  have heq : (E k V'' h_step_hyp_21826 G').SchemesCurvesNs26 (E k V'' h_step_hyp_21826 H') :=
    hinv k V'' h_step_hyp_21826 G' H' h_step_hyp_25840.some h_step_hyp_6918.some
  have s2' : SchemesCurvesNs138 c (E k V'' h_step_hyp_21826 H') (E k V polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934)) :=
    s2.schemes_curves_prop_of_surj_scheme_lem_10
      (fun i hi => h_step_hyp_2004 k V polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934) i hi)
  have h_ne_zero_hyp_2002 : SchemesCurvesNs138 u ((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u)
      (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) :=
    schemes_curves_prop_of_scheme_lem_712 (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) u
  have hB' : SchemesCurvesNs566 u ((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272
      (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) := h_ne_zero_hyp_2002.schemes_curves_prop_of_scheme_lem_422
  have h_compact_hyp_6 : SchemesCurvesNs138 c
      ((((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272).schemeDef_66 c)
      (((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272) :=
    schemes_curves_prop_of_scheme_lem_712
      (((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272) c
  have hC : SchemesCurvesNs566 (c ≫ u)
      ((((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272).schemeDef_66 c)
      (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) := hB'.schemes_curves_prop_of_surj_scheme_lem_6 h_compact_hyp_6
  have heq2 : (E k V'' h_step_hyp_21826 G').SchemesCurvesNs26
      ((((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272).schemeDef_66 c) := s1.absDef_28 hC
  have hdesc : (E k V polynomial_rings_eq_lem_934 (C.IsCoreArithmeticExistsPred526 k V polynomial_rings_eq_lem_934)).SchemesCurvesNs26
      (((E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)).schemeDef_66 u).schemesCurvesDef_272) :=
    SchemesCurvesNs138.core_arithmetic_prop_lem_28 s2' h_compact_hyp_6 (heq.symm.trans heq2)
  exact hB'.core_arithmetic_prop_lem_14 hdesc.symm

theorem schemes_curves_prop_of_scheme_lem_554 (E : SchemesCurvesNs868.{u})
    (C : SchemeSchemeStruct.{u})
    (hinv : E.SchemeStruct84) (h_step_hyp_1320 : E.SchemeStruct2)
    (h_step_hyp_2004 : E.SchemeStruct26)
    (hS : ClosedSchemeStruct6.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (h_step_hyp_59650 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q []) :
    SchemeStruct90 (E.schemesCurvesDef_410 C.IsCoreArithmeticExistsPred526) := by
  intro k _ _ Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 _ _ _ _ _ _ _ _ φ _ hφ
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  exact schemes_curves_prop_of_scheme_lem_294 E C hinv h_step_hyp_1320 h_step_hyp_2004 hS polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 k Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934
    φ 0 hφ

theorem schemes_curves_prop_of_scheme_lem_158 (E : SchemesCurvesNs868.{u})
    (C : SchemeSchemeStruct.{u})
    (hinv : E.SchemeStruct84) (h_step_hyp_1320 : E.SchemeStruct2)
    (h_step_hyp_2004 : E.SchemeStruct26)
    (hS : ClosedSchemeStruct6.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (h_step_hyp_59650 : ∀ (k : Type u) [Field k] [CharZero k] (A : Scheme.{u})
      (q : A ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q []) :
    SchemeStruct36 (E.schemesCurvesDef_410 C.IsCoreArithmeticExistsPred526) := by
  intro k _ _ Y W polynomial_rings_eq_lem_6492 matrix_linear_eq_lem_7568 _ _ _ _ _ _ _ _ φ _ hφ hsurj
  have : AlgebraicGeometry.SmoothOfRelativeDimension 0 φ := inferInstance
  have : AlgebraicGeometry.Surjective φ := ⟨hsurj⟩
  have hpb : SchemesCurvesNs566 φ (E k W matrix_linear_eq_lem_7568 (C.IsCoreArithmeticExistsPred526 k W matrix_linear_eq_lem_7568)) (E k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492)) :=
    schemes_curves_prop_of_scheme_lem_294 E C hinv h_step_hyp_1320 h_step_hyp_2004 hS polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650 k Y W polynomial_rings_eq_lem_6492 matrix_linear_eq_lem_7568
      φ 0 hφ
  exact hpb.schemes_curves_prop_of_surj_scheme_lem_10
    (fun i hi => h_step_hyp_2004 k Y polynomial_rings_eq_lem_6492 (C.IsCoreArithmeticExistsPred526 k Y polynomial_rings_eq_lem_6492) i hi)

end SchemesCurvesNs936

end
