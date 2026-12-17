module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

theorem aux_lem_24666 (hInt : integrableWeierstrassComplexDef) (h_step_16022 : auxDef_12820) : weierstrassComplexDef :=
  h_step_16022 hInt

theorem aux_lem_17259 (hInt : integrableWeierstrassDef) (h_step_16022 : auxDef_6977) :
    weierstrassDef_37 :=
  h_step_16022 hInt

theorem aux_lem_17353 (aux_sym_6448 : complexFinsetSumDef_4) (h_step_41842 : auxDef_3669) :
    weierstrassComplexNormDef_2 :=
  h_step_41842 aux_sym_6448

theorem aux_lem_3035 (aux_sym_6448 : complexFinsetSumDef_4) (h_step_41842 : auxDef_3669)
    (h_step_28906 : auxDef_4800) : weierstrassComplexDef_28 :=
  h_step_28906 (h_step_41842 aux_sym_6448)

theorem aux_lem_24986 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (h_step_36834 : integrableWeierstrassDef) (h_step_4839 : auxDef_6977) (aux_sym_6448 : complexFinsetSumDef_4)
    (h_step_41842 : auxDef_3669) (hDiv : AuxNs6130) (h_step_17875 : auxDef_9450)
    (h_step_30949 : auxDef_7977) : auxDef_481 :=
  fun habc ↦ h_step_30949 (h_step_20380 h_step_54114) (h_step_4839 h_step_36834) (h_step_41842 aux_sym_6448) hDiv (h_step_17875 habc)

theorem aux_lem_14822 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (hComp : auxDef_9760) : weierstrassNumberFieldLogDef_4 :=
  hComp (h_step_20380 h_step_54114)

theorem aux_lem_14076 (h_step_18817 : weierstrassNumberFieldDef_13) (h_step_22293 : auxDef_4214)
    (h_step_4434 : weierstrassNumberFieldFinrankDef_29) (h_step_400 : weierstrassNumberFieldLogDef_5) (h_step_20231 : weierstrassNumberFieldFinrankDef_3)
    (h_step_27543 : auxDef_9295) : weierstrassNumberFieldLogDef_2 :=
  h_step_27543 (h_step_22293 h_step_18817) h_step_4434 h_step_400 h_step_20231

theorem aux_lem_18573 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (hComp : auxDef_9760) (h_step_18817 : weierstrassNumberFieldDef_13) (h_step_22293 : auxDef_4214)
    (h_step_4434 : weierstrassNumberFieldFinrankDef_29) (h_step_400 : weierstrassNumberFieldLogDef_5) (h_step_20231 : weierstrassNumberFieldFinrankDef_3)
    (h_step_27543 : auxDef_9295) (h_step_30949 : auxDef_8785) : auxDef_1163 :=
  (h_step_30949 (aux_lem_14076 h_step_18817 h_step_22293 h_step_4434 h_step_400 h_step_20231 h_step_27543)
    (aux_lem_14822 h_step_54114 h_step_20380 hComp)).1

theorem aux_lem_971 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (hComp : auxDef_9760) (h_step_18817 : weierstrassNumberFieldDef_13) (h_step_22293 : auxDef_4214)
    (h_step_4434 : weierstrassNumberFieldFinrankDef_29) (h_step_400 : weierstrassNumberFieldLogDef_5) (h_step_20231 : weierstrassNumberFieldFinrankDef_3)
    (h_step_27543 : auxDef_9295) (h_step_30949 : auxDef_8785) : auxDef_2912 :=
  (h_step_30949 (aux_lem_14076 h_step_18817 h_step_22293 h_step_4434 h_step_400 h_step_20231 h_step_27543)
    (aux_lem_14822 h_step_54114 h_step_20380 hComp)).2

theorem aux_lem_20022 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (hInt : auxDef_2113) (h_step_6760 : auxDef_4039) (h_step_18817 : weierstrassDef_67)
    (h_step_31185 : auxDef_2401) (hTop : auxDef_4954) : weierstrassLogDef_9 :=
  hTop (h_step_20380 h_step_54114) fun ε K hε hε' hK h ↦
    h_step_31185 ε K hε hε' hK h_step_18817 (h_step_6760 ε K hε hε' hK (hInt ε K h))

theorem aux_lem_2696 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (h_step_52461 : weierstrassComplexNormDef_4) (h_step_17875 : auxDef_2653) (h_step_2900 : weierstrassCoprimeDef_2)
    (h_step_30895 : auxDef_1445) : auxDef_4516 :=
  fun h ↦ h_step_30895 h_step_2900 (h_step_17875 (h_step_20380 h_step_54114) h_step_52461 h)

theorem aux_iff_lem_1373 (aux_sym_6973 : auxDef_481) (h_step_41315 : auxDef_4516) :
    aux_decl_844 ↔ weierstrassLogDef_7 :=
  ⟨fun h ↦ (aux_sym_6973 h).1, h_step_41315⟩

theorem aux_lem_32639 (h_step_14129 : weierstrassComplexDef_18) (h_step_28906 : auxDef_7671) :
    weierstrassComplexDef_9 :=
  h_step_28906 h_step_14129

theorem aux_lem_8679 (h_step_54114 : integrableWeierstrassComplexDef) (h_step_20380 : auxDef_12820)
    (h_step_52461 : weierstrassComplexNormDef_4) (hComp : auxDef_8781) : weierstrassNumberFieldLogDef_6 :=
  hComp (h_step_20380 h_step_54114) h_step_52461

end AuxNs3019
