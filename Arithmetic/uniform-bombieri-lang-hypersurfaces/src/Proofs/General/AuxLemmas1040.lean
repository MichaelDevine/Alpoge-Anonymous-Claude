module
public import Proofs.General.AuxLemmas1070
public import Proofs.NumberField.NumberFieldMatrix2
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace3
public import Proofs.NumberField.NumberFieldFinrankPrimeLe2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_4246 : weierstrassNumberFieldFinrankDef_41 ∧ weierstrassNumberFieldFinrankDef_47 :=
  aux_lem_16784 aux_lem_7091 aux_lem_28315 aux_lem_14585
    aux_lem_19001 aux_lem_33037 aux_lem_5317
    aux_lem_25532 aux_lem_33229 aux_lem_16417.2.2.2.2.2.1
    aux_lem_8941 aux_lem_26786.1 aux_lem_26786.2.1 aux_lem_26786.2.2.2.1 aux_lem_16417.2.1
    aux_lem_16417.2.2.1 aux_lem_16417.2.2.2.1 aux_lem_16417.2.2.2.2.1 aux_lem_25789
    aux_lem_15430 aux_lem_19025 aux_sym_3441 aux_lem_4624
    aux_lem_23351

theorem aux_lem_26311 : AuxNs6016 :=
  aux_lem_23351

theorem aux_lem_1970 : weierstrassNumberFieldFinrankDef_41 :=
  aux_lem_4246.1

theorem aux_lem_28039 : weierstrassNumberFieldFinrankDef_47 :=
  aux_lem_4246.2

theorem aux_lem_23879 : weierstrassNumberFieldFinrankDef_65 :=
  aux_lem_21824 (aux_lem_31371 aux_lem_27228)
    aux_lem_9473 aux_lem_1970

theorem aux_lem_10121 : weierstrassNumberFieldFinrankDef_2 :=
  aux_lem_15289 aux_lem_23879 aux_lem_28039
    aux_lem_25169 (aux_lem_12379 aux_lem_4627)
    aux_lem_29684 aux_lem_3446

theorem aux_lem_12135 : weierstrassNumberFieldPrimeDef_18 → ∀ A : ℕ → ℕ, (∀ d, aux_sym_6738 d (1 / 100) (A d)) →
    weierstrassNumberFieldFinrankDef_56 (logDef_3 A) ∧ weierstrassPrimeDef_52 (logDef_3 A 1 1) :=
  aux_lem_27575 aux_lem_23879

end AuxNs3019
