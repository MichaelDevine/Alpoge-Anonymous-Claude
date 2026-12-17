import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.Complex.ComplexLe4
import Proofs.General.AuxEqLemmas48

set_option autoImplicit false
namespace AuxNs5875.H
open aux_sym_6671 aux_sym_4729
def auxDef_12933 : Prop := ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_4729.auxDef_12687 F → aux_sym_5021.matrixLinearMapDef_8 F → aux_sym_3388.auxDef_11151 F → AuxNs3530.auxDef_8850 F → AuxNs3530.auxDef_663 F S → complexDef_620 (aux_sym_8270 (aux_sym_8270 F)) S
theorem aux_lem_6756 (aux_sym_7791 : matrixLinearMapDef_13) (aux_sym_9104 : complexProdDef_14) (cmp : auxDef_10406) (con : auxDef_7877) (aux_sym_9535 : auxDef_10669) (aux_sym_4473 : auxDef_11784) (tgt : auxDef_7374) (h : auxDef_11307) (lm : complexDef_563)
    (aux_sym_6127 : AuxNs5269.auxDef_7684 8) (aux_sym_7999 : AuxNs5269.finrankSubfieldComplexDef 8) (aux_sym_8914 : aux_sym_6445.matrixComplexCompactDef) (aux_sym_6588 : aux_sym_6445.matrixComplexCardDef) (aux_sym_1716 : AuxNs4685.auxDef_2683) (aux_sym_1552 : AuxNs4685.aux_sym_3618) (aux_sym_6211 : AuxNs4685.finrankDef_46) (aux_sym_10103 : AuxNs4685.intermediateFieldFinrankComplexDef_5) : auxDef_12933 :=
  fun F S g n r s d q v => h cmp con lm aux_sym_6127 aux_sym_7999 _ S (aux_lem_10807 g) (J.aux_lem_20285 n fun R _ => aux_le_lem_8743 (m := 1) (n := 99) g (by decide) R)
    (aux_sym_9535 aux_sym_7791 F S g n r s d) (aux_sym_4473 aux_sym_9104 aux_sym_8914 aux_sym_6588 aux_sym_1716 aux_sym_1552 aux_sym_6211 aux_sym_10103 F S g n q v) (tgt F g r)
end AuxNs5875.H
