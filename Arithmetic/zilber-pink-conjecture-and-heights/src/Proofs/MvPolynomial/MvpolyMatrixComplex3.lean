import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero
import Proofs.MvPolynomial.MvpolyMatrixSubgroup2
import Proofs.MvPolynomial.MvpolyMatrixComplexDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_sym_508 : AuxNs459 → complexSumDef_75 := fun _ => aux_lem_19766
theorem aux_sym_6947 : AuxNs459 → auxDef_5313 → auxDef_798 → AuxNs195 := aux_sym_65
theorem aux_sym_1214 : complexSumDef_75 → auxDef_2370 → AuxNs195 → AuxNs335 := aux_sym_173
theorem aux_sym_5252 : matrixDef_101 := aux_sym_5918
theorem aux_sym_6717 : aux_sym_6390 → matrixDef_101 → aux_sym_6164 := fun _ => aux_sym_10146
theorem aux_sym_6065 : AuxNs459 → aux_sym_11004 → compactDef_3 → aux_sym_10 → ringHomComplexDef_24 → complexSumDef_75 → auxDef_11124 → AuxNs335 → F.aux_sym_10769 → aux_sym_8862 := aux_sym_10046
theorem aux_sym_9464 : AuxNs459 → aux_sym_6390 → aux_sym_1764 → aux_sym_3740 → AuxNs5713 → AuxNs195 → aux_sym_2246 → matrixDef_101 → aux_sym_6164 → aux_sym_11020 := fun _ _ _ => aux_sym_4544
theorem aux_sym_1351 : AuxNs459 → aux_sym_10759 → AuxNs5713 → auxDef_1449 → aux_sym_10 → ringHomComplexDef_24 → auxDef_229 → auxDef_11124 → AuxNs335 → aux_sym_8862 → aux_sym_11020 → F.aux_sym_10769 → aux_sym_10324 :=
  fun a b c d e f _ => aux_sym_6327 a b c d e f
theorem aux_sym_3704 : AuxNs459 → aux_sym_10759 → AuxNs5713 → aux_sym_11004 → compactDef_3 → aux_sym_10 → auxDef_11124 → AuxNs195 → AuxNs335 → aux_sym_6164 → aux_sym_8862 → aux_sym_10324 → F.aux_sym_10769 → aux_sym_6541 :=
  fun a b c d e _ => aux_sym_6317 a b c d e
theorem aux_sym_7440 : AuxNs459 → aux_sym_10759 → AuxNs5713 → aux_sym_11004 → compactDef_3 → AuxNs195 → aux_sym_2246 → aux_sym_6164 → aux_sym_10324 → aux_sym_2359 := aux_sym_4986
theorem aux_sym_2403 : aux_sym_6390 → aux_sym_1764 → auxDef_798 → AuxNs195 → matrixDef_101 → AuxNs4347 := fun _ _ => aux_sym_9575
theorem aux_sym_6134 : auxDef_1590 → aux_sym_122 → aux_sym_1764 → aux_sym_10759 → AuxNs5713 → AuxNs5361 → auxDef_6035 → auxDef_6878 → AuxNs195 → aux_sym_6164 → aux_sym_6541 → aux_sym_2359 → AuxNs4347 → finrankDef_51 := conj
theorem all (o : AuxStruct271) : AuxStruct271 :=
  { o with aux_sym_508 := aux_sym_508, aux_sym_6947 := aux_sym_6947, aux_sym_1214 := aux_sym_1214, aux_sym_5252 := aux_sym_5252, aux_sym_6717 := aux_sym_6717, aux_sym_6065 := aux_sym_6065, aux_sym_9464 := aux_sym_9464, aux_sym_1351 := aux_sym_1351,
           aux_sym_3704 := aux_sym_3704, aux_sym_7440 := aux_sym_7440, aux_sym_2403 := aux_sym_2403, aux_sym_6134 := aux_sym_6134 }

end aux_sym_918
end aux_sym_9078
