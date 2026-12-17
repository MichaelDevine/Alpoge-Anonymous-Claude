import Proofs.Scheme.SchemeMod8
import Proofs.Scheme.SchemeNumberFieldFinrankLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq27
import Proofs.NumberField.NumberFieldPlaceMatrixLe20
import Proofs.NumberField.NumberFieldPlaceFinrankNeZero3
import Proofs.Valuation.ValuationMatrixDetLe2
import Proofs.Scheme.SchemeIntermediateFieldNumberField18
import Proofs.Submodule.FinrankSubmoduleLinearMapLe4

namespace aux_sym_5167.AuxNs6225

open AuxNs9 AuxStruct276

theorem aux_lem_21062 : AuxNs1402.auxDef_11391 := AuxNs1402.aux_lem_23805 aux_sym_6199 (AuxNs6291.AuxNs105.done AuxNs6291.aux_sym_97).2.2.1

theorem aux_lem_3497 : AuxNs1402.numberFieldFinrankFinsetDef_5 :=
  have v := aux_sym_4581.aux_sym_8186 aux_sym_6199
  have t := Loc.aux_sym_6476 aux_sym_6199 (AuxNs36.done aux_sym_6199) v
  AuxNs1402.aux_sym_864 aux_sym_6199 (AuxNs6291.AuxNs105.done AuxNs6291.aux_sym_97).2.2.1 v aux_sym_2113 aux_lem_12154 aux_lem_29327 (Loc.done t).2.1
    aux_lem_21062 (AuxNs1402.aux_sym_7010 aux_sym_6199.aux_sym_5632) (AuxNs1402.index t)

theorem aux_lem_9477 (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38) (p : ∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g)
    (s : AuxNs112.auxDef_12058) : auxDef_11444 ∧ auxDef_10132 :=
  have g := aux_lem_293 k w
  AuxNs1402.aux_lem_6639 g.place (aux_sym_3661.AuxNs624 g.aux_sym_6791 g.aux_sym_9971 g.aux_sym_2496 g.aux_sym_7349 g.aux_sym_8856 g.aux_sym_8097)
    (aux_sym_3661.AuxNs5182 g.aux_sym_6791 g.place) (aux_lem_22476 k w) p aux_lem_3497 (AuxNs1402.aux_lem_33068 g) (AuxNs1402.aux_lem_22821 k g.aux_sym_5632 s)
    (AuxNs1402.aux_decl_169 g aux_lem_29327)

end aux_sym_5167.AuxNs6225
