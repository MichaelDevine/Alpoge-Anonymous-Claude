import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNs168
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGaloisEqPart5
import Proofs.MatrixLinear.VariantsSchemesCurvesNe
import Proofs.MatrixLinear.VariantsMatrixDetEq
import Proofs.MatrixLinear.VariantsMatrixLinearEq

namespace Arithmetic2.CoreArithmeticNs3662.Variants

theorem done (h : CoreArithmeticNs168) : CoreArithmeticStruct224 ∧ CoreArithmeticStruct128 ∧ IsCoreArithmeticEqPred2592 ∧ DegStruct10 ∧ WittSubspaceWeightsNs4 :=
  have c := h.polynomial_rings_mem_of_has_deriv_deriv_lem
  have a := h.val_fld_1726 c
  have G : Ground := ⟨c, a, h.val_fld_966 c a⟩
  have K := h.loc G
  have W := (h.forms G K).1
  have m := (h.val_fld_886 G K W).1
  have r := h.core_arithmetic_prop_lem_22
  ⟨artin_galois_eq_lem_7538 a, artin_galois_eq_lem_7378 (artin_galois_eq_lem_7538 a) r.schemes_curves_eq_lem_248 r.connected,
    matrix_linear_prop_lem_2326 c a m W.forms W.val_fld_1894 r.combinatoricsGraphDef_454 r.schemes_curves_eq_lem_248 r.val_fld_3044 (matrix_linear_eq_lem_1154 c m W.forms W.val_fld_1894 r.connected)
      (matrix_linear_eq_lem_9882 G K (h.nodal G K W m).2), a, W.forms⟩

end Arithmetic2.CoreArithmeticNs3662.Variants
