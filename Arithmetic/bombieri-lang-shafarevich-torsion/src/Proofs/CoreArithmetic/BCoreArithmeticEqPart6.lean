import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic3942
import Proofs.CoreArithmetic.WCoreArithmetic1502
import Proofs.CoreArithmetic.SmoothHypersurfacesCoreArithmetic890
import Proofs.CoreArithmetic.TopCoreArithmeticEqPart5
import Proofs.CoreArithmetic.CoreArithmeticNs768CoreArithmeticEq

open UniformBounds.Top

namespace ProjectiveVarieties.B

theorem core_arithmetic_eq_lem_4522 : PolynomialRingsStruct298 :=
  have o := core_arithmetic_eq_lem_15082
  have u := core_arithmetic_eq_lem_4462
  have q := core_arithmetic_prop_lem_140
  have y := core_arithmetic_prop_lem_3942
  have z := core_arithmetic_eq_lem_13022
  have l := core_arithmetic_prop_lem_764
  have w := W.core_arithmetic_prop_lem_1502
  have e := E.core_arithmetic_eq_lem_20606.val_fld_2690
  have h_step_hyp_61300 := y.resolve z
  have h_step_hyp_37604 := y.val_fld_5226 z o.val_fld_4424
  have h_step_hyp_48718 := y.val_fld_5438 z (q.null o) (y.val_fld_4428 z)
  have h_step_hyp_18834 := y.val_fld_5654 (q.val_fld_6412 o) (q.val_fld_3758 o) (y.val_fld_4428 z)
    (y.val_fld_518 z (y.IsAbsEqZeroPred18 z (y.val_fld_754 z) (y.val_fld_5422 z))) (y.val_fld_4298 z)
  have h_eq_hyp_880 := q.matrix_linear_mem_of_val_lem o
  have h_eq_hyp_1788 := q.val_fld_3980 o u
  have h_eq_hyp_2084 := q.val_fld_6650 o u h_eq_hyp_1788
  have h_step_hyp_57534 := q.artin_galois_prop_lem_1672 o u h_eq_hyp_880 h_eq_hyp_1788 h_eq_hyp_2084
  have h_eq_hyp_7482 := q.rings o
  have h_eq_hyp_1226 := q.abelianHeightsDef_404 o u
  have h_eq_hyp_7824 := q.product o u h_eq_hyp_1226
  have hRoot := q.root o u
  have h_eq_hyp_3934 := q.val_fld_5812 o
  have h_eq_hyp_1872 := q.val_fld_5772 o
  have h_step_hyp_53664 := q.val_fld_5140 o
  have h_eq_hyp_1392 := q.polynomial_rings_le_lem_78 o
  have h_step_hyp_32798 := q.measurable_det_deriv_subset_lem o
  have h_step_hyp_1640 := q.null o
  have h_eq_hyp_44 := q.card_le_lem_860 o
  have h_eq_hyp_1814 := q.val_fld_1960 o h_eq_hyp_44
  have h_eq_hyp_1338 := q.val_fld_404 o h_step_hyp_32798 h_step_hyp_1640 h_eq_hyp_1814
  have h_eq_hyp_3450 := q.val_fld_6412 o
  have h_eq_hyp_1014 := q.val_fld_3758 o
  have h_eq_hyp_266 := q.val_fld_2658 o h_eq_hyp_1014
  have h_eq_hyp_392 := q.core_arithmetic_eq_lem_1296 o
  have h_eq_hyp_2882 := q.connected o
  have h_eq_hyp_6090 := q.bounded o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_392 h_eq_hyp_2882 h_step_hyp_48718
  have h_eq_hyp_6546 := q.val_fld_4512 o h_eq_hyp_392
  have h_eq_hyp_4414 := q.val_fld_5634 o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_392
  have h_eq_hyp_4228 := q.mvpolyPolyMvpolyDef_172 o
  have h_eq_hyp_9758 := q.val_fld_686 o
  have h_eq_hyp_7234 := q.convex_measure_prop_of_closed_lem o h_eq_hyp_3450 h_eq_hyp_1014 h_step_hyp_18834
  have h_eq_hyp_8652 := q.line o h_eq_hyp_3450 h_eq_hyp_266 h_eq_hyp_1014 h_eq_hyp_392 h_step_hyp_18834
  have h_eq_hyp_1810 := q.val_fld_5552 o h_eq_hyp_392
  have h_eq_hyp_3416 := q.val_fld_2376 o h_eq_hyp_7482 h_eq_hyp_392 h_eq_hyp_7234 h_eq_hyp_8652 h_eq_hyp_1810 h_eq_hyp_9758
  have h_eq_hyp_7524 := q.val_fld_3276 o h_eq_hyp_4228 h_eq_hyp_9758 h_eq_hyp_3416
  have h_eq_hyp_306 := q.core_arithmetic_eq_lem_8462 o u
  have h_eq_hyp_1446 := q.val_fld_4608 o
  have h_eq_hyp_5810 := q.val_fld_1066 o
  have la := w.witt_subspace_eq_of_mvpoly_poly_lem_350 o e
  have matrix_linear_exists_lem_470 := w.val_fld_4270 o e la (w.val_fld_3058 o e la (w.degBound o e) (w.core_arithmetic_eq_lem_23980 o e)
    (w.position o e (E.core_arithmetic_prop_lem_1740.val_fld_3912 o E.core_arithmetic_eq_lem_20606)) (w.IsMatrixLinearIffPred80 o e))
  have matrix_linear_eq_lem_2250 := w.cut o e la (w.val_fld_2120 o e)
  ⟨o, u, h_step_hyp_57534, h_eq_hyp_7482, h_eq_hyp_7824, hRoot, h_eq_hyp_3934, h_eq_hyp_1872, h_step_hyp_53664, h_step_hyp_61300, h_eq_hyp_1392, h_eq_hyp_1338,
    h_eq_hyp_3450, h_eq_hyp_266, h_eq_hyp_392, h_eq_hyp_6090, h_step_hyp_37604, h_eq_hyp_6546, h_eq_hyp_4414, h_eq_hyp_7524, h_eq_hyp_306,
    h_eq_hyp_880, h_eq_hyp_1788, h_eq_hyp_2084, h_eq_hyp_1446, h_eq_hyp_5810,
    l.val_fld_6188 o.sat o.gen o.cramer o.radical o.val_fld_4662 o.prop_fld_1726 o.solutions o.reg
      (l.val_fld_1248 o.gen o.radical o.schemes_curves_ne_zero_lem_170 o.prop_fld_1726 o.solutions o.reg), SmoothHypersurfaces.core_arithmetic_prop_lem_2436.glue, SmoothHypersurfaces.core_arithmetic_eq_lem_7966, la,
    matrix_linear_eq_lem_2250, matrix_linear_exists_lem_470, w.order o e, w.val_fld_4660 o e la matrix_linear_exists_lem_470 matrix_linear_eq_lem_2250 (w.generator o e h_step_hyp_53664 (w.order o e)), core_arithmetic_eq_lem_4902, core_arithmetic_eq_lem_25228, core_arithmetic_eq_lem_1170, core_arithmetic_eq_lem_2280,
    core_arithmetic_eq_lem_5000, core_arithmetic_eq_lem_11814, core_arithmetic_eq_lem_25274, fun k K _ c _ _ _ g => UniformBounds.CoreArithmeticNs768.core_arithmetic_eq_lem_21334 core_arithmetic_eq_lem_806 core_arithmetic_eq_lem_5000 core_arithmetic_eq_lem_5950 core_arithmetic_eq_lem_17932 core_arithmetic_eq_lem_11738 k K c g⟩

end ProjectiveVarieties.B
