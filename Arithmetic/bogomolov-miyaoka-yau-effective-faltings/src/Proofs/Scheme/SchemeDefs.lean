import Proofs.Scheme.SchemeLe
import Proofs.Scheme.SchemeIntermediateFieldNumberField19
import Proofs.Scheme.SchemeIntermediateFieldNumberField25
import Proofs.Scheme.SchemeSheafIntermediateFieldMem
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero3
import Proofs.Scheme.SchemeIntermediateFieldNumberField22
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero4
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldMem2
import Proofs.Scheme.SchemeIntermediateFieldNumberField32
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldIff
import Proofs.Scheme.SchemeSheafIntermediateFieldExists
import Proofs.Scheme.SchemeGaloisIntermediateField3
import Proofs.Scheme.SchemeIntermediateFieldNumberField20
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldIff3
import Proofs.Scheme.MeasureSchemeIntermediateFieldLe
import Proofs.Scheme.SchemeIntermediateFieldNumberField11
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEqZero
import Proofs.Scheme.SchemeSheafIntermediateFieldIff
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq7
import Proofs.Scheme.SchemeGaloisIntermediateFieldIff
import Proofs.Scheme.SchemeIntermediateFieldNumberField36
import Proofs.Scheme.SchemeGaloisIntermediateField2
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEqZero2
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq2
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq4
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq8
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq13

namespace aux_sym_5167.AuxNs6225.Scheme

structure AuxNs5072 : Prop where
  aux_sym_9971 : numberFieldDerivationAlgHomDef
  fld_1750 : ringHomAlgHomComplexDef_3
  aux_sym_2496 : AuxNs92
  fld_2239 : algHomDef_251
  aux_sym_7349 : finrankSubmoduleLinIndepDef_3
  aux_sym_8957 : algHomSubfieldDef
  fld_2952 : numberFieldDef_99
  aux_sym_8856 : mvpolyFinrankAlgHomDef_2
  aux_sym_8097 : AuxStruct14
  aux_sym_10633 : AuxNs6103
  fld_2601 : placeAlgHomDef
  aux_sym_7155 : numberFieldDef_41

theorem aux_decl_453 (k : AuxStruct70) (c : AuxNs6291.AuxNs2638) : AuxNs5072 :=
  have h_step_1117 : AuxNs137 := AuxNs875
  have h_step_42196 : derivationRingHomDef := aux_lem_26851 k
  have h_step_22005 : derivationIdealLocalizationDef := aux_lem_21556 k
  have h_step_8762 : linIndepAlgHomCardDef := AuxNs6584
  have h_step_48623 : auxDef_85 := AuxNs1908 k h_step_1117
  have h_step_2658 : AuxNs460 := AuxNs2669 h_step_1117 h_step_48623
  have h_step_56056 : AuxNs464 := AuxNs2391
  have h_step_14098 : auxDef_128 := AuxNs5548
  have h_step_19551 : aux_sym_223 := AuxNs2178 h_step_1117 h_step_14098
  have h_step_28111 : aux_sym_2892 := AuxNs4468
  have h_step_15768 : schemeRingHomAlgHomDef_6 := AuxNs3365 k
  have h_step_53991 : AuxNs4935 := AuxNs4339 k h_step_1117 h_step_42196 h_step_22005 h_step_28111 h_step_15768
  have h_step_17539 : AuxNs6103 := AuxNs4898 k h_step_1117 h_step_8762 h_step_53991
  have h_step_23130 : numberFieldDef_41 := AuxNs3012 k h_step_1117
  have h_step_36409 : numberFieldDerivationAlgHomDef := AuxNs2892 k
  have h_step_25518 : AuxNs92 := aux_lem_24122 k
  have h_step_47394 : algHomDef_251 := AuxNs1602 c k
  have h_step_51464 : finrankSubmoduleLinIndepDef_3 := AuxNs4793 c h_step_25518 h_step_47394
  have h_step_30146 : algHomSubfieldDef := aux_sym_7351
  have h_step_44889 : algHomFinsetSumDef_8 := aux_lem_9448 h_step_1117 h_step_14098 h_step_25518 h_step_30146
  have h_step_6522 : placeAlgHomDef := AuxNs1920 h_step_1117 h_step_2658 h_step_56056 h_step_19551 h_step_51464 h_step_44889
  have h_step_5265 : integralPolyTraceDef_2 := AuxNs4476 k
  have h_step_29556 : ringHomAlgHomComplexDef_3 := AuxNs5815 c k h_step_5265
  have h_step_27799 : mvpolyFinrankAlgHomDef_2 := AuxNs6632 h_step_25518
  have h_step_11859 : numberFieldDef_99 := aux_lem_18820 k
  have h_step_33455 : AuxStruct14 := AuxNs2681 c k
  ⟨h_step_36409, h_step_29556, h_step_25518, h_step_47394, h_step_51464, h_step_30146, h_step_11859,
    h_step_27799, h_step_33455, h_step_17539, h_step_6522, h_step_23130⟩

theorem done : AuxStruct70 → AuxNs6291.AuxNs2638 → (∀ g, 2 ≤ g → AuxNs2369.numberFieldMvpolyFinrankDef_65 g) → numberFieldDef_202 → numberFieldFinrankFinsetDef_23 :=
  aux_lem_324 AuxNs875 aux_lem_26851 aux_lem_21556 AuxNs6584 AuxNs1908 AuxNs2669 AuxNs2391 AuxNs5548 AuxNs2178 AuxNs4468
    AuxNs3365 AuxNs4339 AuxNs4898 AuxNs3012 AuxNs2892 aux_lem_24122 AuxNs1602 AuxNs4793 aux_sym_7351 aux_lem_9448 AuxNs1920 AuxNs4476
    AuxNs5815 AuxNs6632 aux_lem_18820 AuxNs2681 AuxNs3421

end aux_sym_5167.AuxNs6225.Scheme
