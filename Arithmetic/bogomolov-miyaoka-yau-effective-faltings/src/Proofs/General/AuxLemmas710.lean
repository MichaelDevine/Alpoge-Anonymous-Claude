import Proofs.General.AuxLemmas905
import Proofs.General.AuxLemmas945
import Proofs.NumberField.NumberFieldPolyAlgHom3

namespace aux_sym_5167.AuxNs6225.aux_sym_956

theorem aux_sym_8788 : AuxStruct41 :=
  have a := AuxNs2369.aux_lem_1585.aux_lem_293 (AuxNs2369.aux_sym_7389.before AuxNs2369.aux_lem_20643)
  have b := AuxNs2369.AuxNs409.aux_lem_2201 AuxNs2369.aux_decl_887 a aux_sym_7962.aux_sym_279.AuxNs3568
  have s := AuxNs2369.AuxNs409.aux_sym_7389
  have u := s.fld_140 b
  have v := s.fld_2238 b u
  ⟨AuxStruct276.aux_sym_6791, AuxStruct276.aux_sym_6199.aux_sym_5632, AuxStruct276.change, a.aux_sym_9854, a.aux_sym_9264, AuxNs2369.aux_decl_887.fld_1299 a, b.aux_sym_4316,
    AuxNs2369.aux_decl_887.fld_280 a, s.fld_1328 b, s.fld_2298 b, s.fld_965 b,
    AuxNs2369.AuxNs409.aux_sym_1114.fld_2628, u, v, s.fld_2620 b, s.fld_1790 b u v, s.fld_1964 b u v,
    s.fld_567 b⟩

theorem aux_sym_4681 : submoduleDef_79 ∧ finrankSubmoduleLogDef ∧ auxDef_11711 ∧ finrankDef_70 :=
  ⟨aux_sym_5091 aux_sym_8788, aux_lem_7474 aux_sym_8788, aux_sym_9672 aux_sym_8788, aux_lem_23819 aux_sym_8788⟩

theorem aux_sym_8699 : finrankLogNnrealDef_2 ∧ schemeDef_101 ∧ schemeNumberFieldCardDef ∧ schemeNumberFieldSumDef ∧ finrankDef_23 ∧ auxDef_559 :=
  ⟨aux_lem_23112 aux_sym_8788, aux_lem_31757 aux_sym_8788, aux_lem_20310 aux_sym_8788, aux_lem_29347 aux_sym_8788, aux_lem_18578 aux_sym_8788, aux_lem_10649 aux_sym_8788⟩

theorem row : AuxNs377 ∧ numberFieldDef_133 ∧ AuxNs5070 :=
  aux_lem_31621 aux_sym_8788 aux_lem_33030 AuxNs6225.exact aux_lem_21059 aux_lem_4851 aux_lem_19543 aux_lem_16566 aux_lem_18785

theorem globalModel : schemeDef_111 := aux_lem_18494 aux_sym_8788 AuxStruct276.aux_sym_7810.1 AuxStruct276.aux_sym_7810.2.1

end aux_sym_5167.AuxNs6225.aux_sym_956
