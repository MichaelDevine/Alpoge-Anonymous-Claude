import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.LinearRecurrence.PolynomialRingsNs1842CoreArithmeticEq
import Proofs.SchemesCurves.SchemesCurvesNs816SchemesCurves1270
import Proofs.SchemesCurves.CoreArithmeticNs2554SchemesCurvesMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2308CoreArithmetic2720
import Proofs.SchemesCurves.SchemesCurvesNs320SchemesCurvesExists
import Proofs.SchemesCurves.CoreArithmeticNs2554SchemesCurvesExists
import Proofs.CoreArithmetic.CoreArithmeticNs1116NormsCoeffDegNorm

namespace Arithmetic2.CoreArithmeticNs1558
open AbcStatement Arithmetic2.V Arithmetic2.V.SchemeSetting Arithmetic2.V.SharpForm Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs2554 Arithmetic2.PolynomialRingsNs1842

structure WittSubspaceNs1034 : Prop where
  frames : PolynomialRingsNs1842.WittSubspaceNs1034
  val_fld_4404 : PolynomialRingsNs1722
  val_fld_1320 : CoreArithmeticNormsNs
  val_fld_5840 : CoreArithmeticNs3898
  val_fld_3344 : CoreArithmeticNs2816
  val_fld_6514 : CoreArithmeticNs1736
  val_fld_6226 : CoreArithmeticNs2886

theorem core_arithmetic_eq_lem_16688 (p : WittSubspaceNs1034) : IsSchemesCurvesEqPred122 :=
  have k := core_arithmetic_eq_lem_10670
  p.val_fld_5840 k.card_le_lem_860 k.dual core_arithmetic_eq_lem_14920.reg schemes_curves_eq_lem_1550 (k.val_fld_3284 matrix_linear_ne_zero_lem_526) core_arithmetic_eq_lem_136.regular p.frames.combinatorics_graph_eq_lem_5172
    (core_arithmetic_eq_lem_10016 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_136.transfer) (witt_subspace_le_lem_1282 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.linear core_arithmetic_eq_lem_136.transfer)
    (abelian_heights_lt_lem_20 k.card_le_lem_860 core_arithmetic_eq_lem_17088.core_arithmetic_eq_lem_16344 core_arithmetic_eq_lem_17088.bounded core_arithmetic_eq_lem_17088.root core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_14920.dependent core_arithmetic_eq_lem_136.transfer)
    (p.val_fld_4404 (schemes_curves_eq_lem_416 schemes_curves_eq_lem_2388 schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948 core_arithmetic_eq_lem_136.base)
      core_arithmetic_eq_lem_136.sizes (linear_recurrence_eq_lem_786 core_arithmetic_eq_lem_136 p.frames) fun g => linear_recurrence_eq_lem_632 core_arithmetic_eq_lem_136 p.frames (g + 1))
    (p.val_fld_1320 k.card_le_lem_860 core_arithmetic_eq_lem_14920.reg core_arithmetic_eq_lem_136.transfer)

theorem core_arithmetic_prop_lem_1570 (p : WittSubspaceNs1034) : CoreArithmeticNs1558.IsCoreArithmeticEqPred600 ∧ IsSchemesCurvesEqPred234 schemesCurvesDef_872 := by
  have h := core_arithmetic_eq_lem_16688 p _ _ linear_recurrence_eq_lem_972
  beta_reduce at h
  exact (p.val_fld_6514 (p.val_fld_3344 core_arithmetic_eq_lem_136.coreArithmeticDef_1626)).1 h

theorem core_arithmetic_prop_lem_990 (p : WittSubspaceNs1034) : IdealStruct84 ∧ IdealStruct54 ∧ (IsLogEqPred4 → IdealStruct46) :=
  have atlas := schemes_curves_eq_lem_3776 artin_galois_eq_lem_9918 schemes_curves_eq_lem_668 schemes_curves_eq_lem_132
    (schemes_curves_eq_lem_2096 schemes_curves_eq_lem_132)
  have poly := abs_eq_lem_1114 core_arithmetic_eq_lem_14218
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := core_arithmetic_eq_lem_9320 (artin_galois_eq_lem_9092 polynomial_rings_eq_lem_5108 val_le_lem_260) atlas core_arithmetic_eq_lem_10670.dual
    scheme_mem_lem_2
  have divisor := CompleteVarieties.core_arithmetic_exists_lem_432 core_arithmetic_eq_lem_14218 poly schemes_curves_eq_lem_3838
  have ideal := CoreArithmeticNs2554.core_arithmetic_exists_lem_432 core_arithmetic_eq_lem_14218 poly schemes_curves_eq_lem_3838
  have bounded := (core_arithmetic_eq_lem_1186 core_arithmetic_eq_lem_14218 atlas matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_eq_lem_10670.dual schemes_curves_eq_lem_2596
    matrix_linear_eq_lem_948 poly divisor schemes_curves_eq_lem_1298 ideal_supp_scheme_eq_lem_4 ideal _ core_arithmetic_eq_lem_7868.2 _).1
    (core_arithmetic_prop_lem_1570 p).2
  ⟨bounded, schemes_curves_eq_lem_610 core_arithmetic_eq_lem_14218 schemes_curves_eq_lem_668 bounded,
    p.val_fld_6226 core_arithmetic_eq_lem_14218 atlas matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_eq_lem_10670.dual schemes_curves_eq_lem_2596 matrix_linear_eq_lem_948 poly divisor
      schemes_curves_eq_lem_1298 ideal_supp_scheme_eq_lem_4 ideal _ core_arithmetic_eq_lem_7868.2⟩

end Arithmetic2.CoreArithmeticNs1558
