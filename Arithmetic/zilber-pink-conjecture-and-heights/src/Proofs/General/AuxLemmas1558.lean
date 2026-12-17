import Proofs.General.AuxLemmas1645
import Proofs.Complex.ComplexDefs
import Proofs.General.AuxLemmas1623
import Proofs.General.AuxLemmas1578
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq24
import Proofs.MvPolynomial.MvpolyPolyMatrixMem7
import Proofs.MvPolynomial.MvpolyPolyMatrix251

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 ComplexNs
theorem aux_lem_19731 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.auxDef_6581 :=
  aux_sym_4729.aux_sym_6445.AuxNs674.aux_sym_205
theorem aux_lem_31218 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.auxDef_4894 :=
  aux_sym_4729.aux_sym_6445.AuxNs674.aux_sym_8914
theorem aux_lem_11127 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.matrixComplexCompactDef :=
  (aux_lem_31218 o) (aux_lem_27751 o) (aux_lem_8778 o) (aux_lem_11885 o) (aux_lem_24274 o)
theorem aux_lem_15043 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.auxDef_12206 :=
  aux_sym_4729.aux_sym_6445.AuxNs674.aux_sym_6588
theorem aux_lem_28244 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.mvpolyComplexEvalDef_25 :=
  aux_sym_4729.aux_sym_6445.AuxNs6331.aux_sym_5033
theorem aux_lem_26466 (o : AuxNs372) : aux_sym_4729.aux_sym_6445.matrixComplexCardDef :=
  (aux_lem_15043 o) (aux_lem_11885 o) (aux_lem_28244 o)
theorem aux_lem_15768 (o : AuxNs372) (S : aux_sym_10109) (n : aux_sym_4729.J.aux_sym_7322 S) : AuxStruct269 S :=
  ⟨n.2, AuxNs3604.aux_lem_22618 (aux_lem_30000 o) S, aux_sym_5420 (up aux_sym_4729.J.aux_lem_4387 16 900) (aux_sym_5420 (up (aux_sym_4729.J.aux_decl_435 n) 16 900) (aux_sym_5420 (up (aux_lem_29933 o) 16 900) (up (aux_lem_13103 o S n) 16 900))),
    up (aux_lem_25639 o) 16 900, up (aux_lem_10504 o) 16 900, up (aux_lem_5726 o S n) 16 900, up (aux_lem_23788 o) 16 900,
    up (aux_lem_19036 o) 16 900, up (aux_lem_2032 o S n) 16 900, up (aux_lem_9992 o S n) 16 900, up (aux_lem_23134 o) 16 900,
    up (aux_lem_7479 o S n) 16 900, aux_sym_4729.AuxNs475.AuxNs366.aux_lem_27734 (aux_lem_30000 o), aux_lem_18288 o, aux_lem_19731 o, aux_lem_11127 o, aux_lem_26466 o,
    aux_lem_11506 o, aux_lem_18778 o, aux_lem_12264 o, aux_lem_23970 o, aux_lem_4795 o⟩
theorem aux_lem_483 (h : AuxNs3007.AuxNs4553) : auxDef_3690 := (aux_sym_4729.aux_exists_lem_475 (aux_lem_1852 ⟨h⟩)).elim fun S n => mid (aux_lem_15768 ⟨h⟩ S n)
end AuxNs5875.J
