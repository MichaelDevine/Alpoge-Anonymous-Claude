import Proofs.Matrix.MatrixZmodFinset4
import Proofs.Matrix.MatrixProdEq
import Proofs.MvPolynomial.MvpolyComplexFinsetLe2
import Proofs.General.AuxLemmas1597
import Proofs.General.AuxLemmas1533
import Proofs.Matrix.MatrixFinrankSubmodule48
import Proofs.MvPolynomial.MvpolyComplexFinset9
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe3
import Proofs.IntermediateField.IntermediateFieldPolyMatrix
import Proofs.Matrix.MatrixDetSubmoduleNeZero17
import Proofs.General.AuxLemmas1482
import Proofs.Norm.NormLe3
import Proofs.MvPolynomial.MvpolyPolyMatrix110
import Proofs.Finset.SubgroupFinsetCard2
import Proofs.Polynomial.PolyMatrixDet67
import Proofs.General.AuxLemmas1519
import Proofs.General.AuxLemmas1595

set_option autoImplicit false
namespace aux_sym_4729.U.AuxNs366
open AuxNs3604 aux_sym_4729.K
variable (o : AuxNs372)
include o

theorem aux_decl_410 : aux_sym_6671.aux_sym_9538.aux_sym_6649 :=
  ⟨aux_lem_18369 o, aux_lem_23700 o, aux_lem_30160 o, aux_lem_29956 o, aux_lem_13487 o, aux_lem_28573 o, aux_lem_32332 o, aux_lem_32439 o, aux_lem_18681 o,
    aux_lem_32324 o, aux_sym_1890 o, aux_sym_1984 o, aux_lem_24715 o, aux_lem_5194 o, aux_lem_7468 o, aux_lem_31280 o, aux_lem_27947 o, aux_lem_29894 o,
    aux_lem_7316 o, aux_lem_20645 o, aux_lem_28377 o, aux_lem_27751 o, aux_lem_25444 o, aux_lem_25270 o, aux_lem_21001 o, aux_lem_1895 o, aux_lem_26516 o,
    aux_lem_14610 o, aux_lem_16239 o, aux_lem_20745 o, aux_lem_28796 o, aux_lem_24004 o, aux_lem_20886 o, aux_lem_6879 o, aux_lem_23568 o,
    aux_lem_27032 o, aux_lem_16371 o⟩
omit o in
theorem aux_sym_407 : auxDef_9569 := AuxNs3201.aux_sym_407 K.AuxNs366.aux_sym_8293 K.AuxNs366.aux_sym_4696 K.AuxNs366.aux_sym_8548 K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_lem_6471
theorem aux_sym_8905 : auxDef_5166 := fun _ ok =>
  have v := aux_decl_410 o
  have s := aux_sym_10402 v.ch (aux_lem_9656 o) v.lv v.aux_sym_10261 v.aux_sym_10622 (aux_lem_23234 o)
  aux_sym_3755.aux_sym_3408 aux_sym_3620.aux_decl_371 (aux_lem_23234 o) v.lv v.aux_sym_10622 v.aux_sym_6886 v.aux_sym_4243 aux_sym_407 K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_sym_4696 aux_sym_9569 s (aux_lem_2625 (F.AuxNs366.aux_decl_371 o) aux_sym_407 K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_sym_4696)
    (IntermediateFieldMvpolyNs37.aux_lem_15213 aux_sym_3620.aux_decl_371 v.aux_sym_10261 v.aux_sym_10622 v.al v.t0 v.aux_sym_5791 v.aux_sym_9088 s AuxStruct4.aux_lem_6572 (low v) AuxStruct4.aux_lem_2892) ok.aux_sym_8744.1 (aux_sym_3755.aux_sym_3409 (F.AuxNs366.aux_sym_251 o) (F.AuxNs366.aux_sym_53 o) ok)
theorem aux_sym_1250 : ∀ F, AuxStruct123 F → auxDef_13442 F → auxDef_3690 :=
  have v := aux_decl_410 o
  aux_lem_27367 aux_sym_3620.aux_decl_371 v.lv v.spec aux_sym_407 K.AuxNs366.aux_lem_10622 (aux_sym_8905 o) (AuxStruct4.aux_lem_8574 v.al v.lv) (aux_lem_14855 v (aux_lem_3175 o) aux_sym_3620.aux_decl_371) 
    (aux_sym_9982 (B.aux_lem_1664 v.lv v.aux_sym_4243 (B.AuxNs6209.aux_sym_1793 v.n1 (aux_lem_7713 o) (aux_lem_13765 o) v.aux_sym_6806 v.p2 v.lv v.aux_sym_10256 v.aux_sym_6849 v.al v.aux_sym_10622 v.aux_sym_9982 v.ho v.aux_sym_6886 v.aux_sym_4243 v.sp
      v.aux_sym_10261) (B.aux_sym_7106.aux_sym_9853 v.lv v.fr))) AuxStruct4.aux_lem_22671
theorem aux_sym_2496 : ∀ F, AuxStruct123 F → auxDef_13442 F → AuxNs92 :=
  have v := aux_decl_410 o
  G.top v.n1 v.aux_sym_6806 (aux_lem_23234 o) v.lv v.aux_sym_6849 v.aux_sym_10622 v.aux_sym_6886 v.fr v.aux_sym_4243 v.ho v.al K.AuxNs366.aux_sym_4696 (F.AuxNs366.aux_sym_251 o) (F.AuxNs366.aux_sym_53 o) aux_sym_6671.AuxNs165.AuxNs3972.aux_sym_1716
    aux_sym_6671.AuxNs165.AuxNs3972.aux_sym_3407 G.aux_sym_8472

end aux_sym_4729.U.AuxNs366
