import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation2

noncomputable section

open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4033 aux_sym_4033.aux_sym_7037 aux_sym_7646.E aux_sym_7646.B

namespace aux_sym_7646.C

def auxDef_13483 : Prop := auxDef_10322 fun Γ _ _ _ _ G => ∀ n d m e, aux_sym_4937 Γ n → aux_sym_4937 Γ d → aux_sym_4937 Γ m → aux_sym_4937 Γ e →
  (aux_sym_4950 Γ fun z => mvpolyEvalDef_6 (e z) (G z)) ∧ aux_sym_4950 Γ fun z => mvpolyEvalSumDef (n z) (d z) (m z) (e z) (G z)

def complexDef_557 : Prop := auxDef_11751 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), aux_sym_4937 Γ E →
  aux_sym_4937 Γ b → aux_sym_4937 Γ p → aux_sym_3583 Γ y → aux_sym_3583 Γ τ → aux_sym_4950 Γ fun a => sumDef_42 (E a) (b a) (y a) (τ a)

def complexDef_353 : Prop := AuxNs1431 fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), aux_sym_4937 Γ p → aux_sym_3583 Γ τ →
  aux_sym_4950 Γ fun z => optionEvalDef_3 (D z).n (k z) (D z).G (D z).y (τ z)

structure AuxStruct259 : Prop extends AlgHomStruct, AuxStruct338 where
  fld_1722 : idealRingHomAevalDef_2
  conductor : AuxNs88
  aux_sym_710 : auxDef_12058
  fld_2000 : auxDef_10983
  fld_2266 : ringHomDef_69
  fld_871 : numberFieldMatrixDetDef_24
  fld_465 : numberFieldFinrankIdealDef_21
  fld_1437 : computableDef_113
  fld_206 : numberFieldFinrankSumDef_3
  fld_2723 : intermediateFieldDerivationRingHomDef_7
  fld_2073 : auxDef_10629
  fld_577 : algHomDef_204
  aux_sym_3110 : AuxNs1254
  fld_275 : numberFieldIdealRingHomDef_2
  aux_sym_5970 : auxDef_298
  fld_2162 : aevalDef_27
  traceDual : aux_sym_4033.AuxNs1765
  hull : aux_sym_4033.AuxNs85
  level : AuxNs2186.AuxStruct27.aux_sym_388
  maps : AuxNs2186.AuxStruct27.AuxNs8

structure AuxStruct91 : Prop extends LogStruct8 where
  fld_889 : mvpolyComplexCoeffDef_10
  fld_251 : mvpolyMatrixDetDef_26
  fld_716 : auxDef_1380

structure AuxStruct295 : Prop where
  gauge : AuxStruct259 → AuxStruct2
  fld_1156 : AuxStruct259 → AuxStruct2 → auxDef_10461
  aux_sym_7512 : AuxStruct259 → aevalDef_16
  fld_8 : AuxStruct259 → AuxStruct2 → aevalDef_16 → auxDef_12709
  fld_2531 : AuxStruct259 → auxDef_5359
  fld_1542 : AuxStruct91 → auxDef_13483
  fld_743 : AuxStruct91 → complexDef_557
  fld_513 : AuxStruct91 → complexDef_353
  fld_1565 : AuxStruct91 → auxDef_13483 → complexDef_557 → complexDef_353 → auxDef_1988 complexDef_628
  fld_138 : AuxStruct259 → derivationSumDef_6 → eventuallyFilterDef_8
  fld_2567 : AuxStruct259 → ringHomDef_42
  fld_953 : AuxStruct259 → optionSumDef_5
  fld_2893 : AuxStruct259 → ringHomAlgHomComplexDef_4
  fld_1766 : AuxStruct259 → numberFieldFinrankRingHomDef_11
  fld_846 : AuxStruct259 → numberFieldRingHomDef_8
  fld_1212 : AuxStruct259 → ringHomAlgHomDef_46 → auxDef_10461 → auxDef_5359 → eventuallyFilterDef_8 → ringHomDef_42 → ringHomAlgHomComplexDef_4 → numberFieldRingHomDef_8 → E.AuxNs416 complexDef_628
  fld_2009 : AuxStruct259 → auxDef_12709 → auxDef_5359 → ringHomDef_42 → numberFieldFinrankLogDef_62 → numberFieldFinrankRingHomDef_11 → numberFieldRingHomDef_8 → AuxNs3287 complexDef_628 → numberFieldFinrankLogDef_25
  fld_2740 : AuxStruct259 → numberFieldFinrankIdealDef_15
  fld_669 : AuxStruct259 → numberFieldFinrankLogDef_25 → numberFieldFinrankIdealDef_15 → idealDef_41
  fld_1034 : AuxStruct259 → idealDef_41 → idealExpFinsetDef
  fld_184 : AuxStruct259 → idealAlgHomCardDef
  fld_1951 : AuxStruct259 → intermediateFieldNumberFieldFinrankDef_39
  fld_1535 : AuxStruct259 → intermediateFieldRingHomAlgHomDef_5
  effective : AuxStruct259 → idealDef_41 → idealExpFinsetDef → idealAlgHomCardDef → intermediateFieldNumberFieldFinrankDef_39 → intermediateFieldRingHomAlgHomDef_5 → AuxNs6685.AuxNs2938
  inst : AuxStruct259 → AuxNs6685.mvpolyIdealDef

theorem aux_lem_19710 (o : AuxStruct259) (f : AuxStruct91) (q : AuxStruct295) (aux_sym_3644 : E.AuxNs255) (h_step_10624 : ringHomAlgHomDef_46) (h_step_2361 : derivationSumDef_6)
    (h_step_48403 : numberFieldFinrankLogDef_62) : AuxNs6685.AuxNs2938 :=
  have h_step_42463 := q.gauge o
  have h_step_38318 := q.fld_1156 o h_step_42463
  have h_step_50564 := q.aux_sym_7512 o
  have h_step_6028 := q.fld_8 o h_step_42463 h_step_50564
  have h_step_52773 := q.fld_2531 o
  have h_step_31455 := q.fld_1542 f
  have h_step_27998 := q.fld_743 f
  have h_step_5486 := q.fld_513 f
  have h_step_41341 := q.fld_1565 f h_step_31455 h_step_27998 h_step_5486
  have h_step_28374 := q.fld_138 o h_step_2361
  have h_step_12000 := q.fld_2567 o
  have h_step_53397 := q.fld_2893 o
  have h_step_2095 := q.fld_1766 o
  have h_step_31520 := q.fld_846 o
  have h_step_53025 := q.fld_1212 o h_step_10624 h_step_38318 h_step_52773 h_step_28374 h_step_12000 h_step_53397 h_step_31520
  have h_step_23241 := aux_sym_3644 _ h_step_41341 h_step_53025
  have h_step_36040 := q.fld_2009 o h_step_6028 h_step_52773 h_step_12000 h_step_48403 h_step_2095 h_step_31520 h_step_23241
  have h_step_2397 := q.fld_2740 o
  have h_step_27696 := q.fld_669 o h_step_36040 h_step_2397
  have h_step_13997 := q.fld_1034 o h_step_27696
  have h_step_23439 := q.fld_184 o
  have h_step_28377 := q.fld_1951 o
  have h_step_11839 := q.fld_1535 o
  have h_step_17255 := q.effective o h_step_27696 h_step_13997 h_step_23439 h_step_28377 h_step_11839
  h_step_17255

end aux_sym_7646.C
