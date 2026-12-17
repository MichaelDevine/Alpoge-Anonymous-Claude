import Proofs.General.AuxLemmas649
import Proofs.Scheme.SchemeSheafIntermediateField

namespace aux_sym_5167.AuxNs5459.AuxNs376

def auxDef_8439 : Prop := idealDef_52 → schemeDef_163

def auxDef_6532 : Prop := auxDef_103 → aux_sym_72 → schemeDef_126 → schemeDef_163 → AuxNs6543

def auxDef_12807 : Prop := complexDef_582 → complexDef_77 → submoduleDef_27 → auxDef_5159 → mvpolyComplexAevalDef_9

def auxDef_4362 : Prop := AuxNs2882 → derivationMvpolyLinearMapDef_2

def auxDef_10792 : Prop := sum_aux_7 → complexDef_582 → AuxNs5779 → auxDef_868 → derivationMvpolyPolyDef_3 →
    mvpolyPolyComplexDef_46 → derivationMvpolyComplexDef

def auxDef_8565 : Prop := mvpolyPolyComplexDef_46 → mvpolyComplexNormDef_8 → mvpolyComplexEvalDef_2

def AuxNs4548 : Prop := mvpolyPolyLinIndepDef_3 → AuxNs279

def auxDef_13112 : Prop := linIndepDef_3 → mvpolyPolyLinIndepDef_2 → mvpolyComplexEventuallyDef_11 → derivationMvpolyComplexDef →
    mvpolyComplexEvalDef_2 → AuxNs279 → auxDef_6821

def auxDef_1443 : Prop := AuxNs2259 → AuxNs6543 → mvpolyComplexAevalDef_9 → derivationMvpolyLinearMapDef_2 → auxDef_6821 →
    mvpolyComplexAevalDef_3

def auxDef_11255 : Prop := LangVojtaGeneratedInternal → auxDef_128 → mvpolyComplexAevalDef_3 → intermediateFieldMvpolyComplexDef_5

structure AuxStruct276 : Prop where
  aux_sym_3381 : sum_aux_7
  aux_sym_2573 : complexDef_582
  aux_sym_5244 : matrixComplexAnalyticDef_2
  aux_sym_8450 : integralComplexDistDef
  aux_sym_8148 : complexDistDef_26
  idempotent : matrixComplexDistDef
  aux_sym_1723 : AuxNs2591
  aux_sym_462 : integrableIntegralComplexDef
  aux_sym_6149 : AuxNs5704
  aux_sym_6303 : matrixComplexAnalyticDef
  aux_sym_9968 : auxDef_5648
  aux_sym_8276 : integralComplexDerivDef_8
  aux_sym_10498 : integralComplexDerivDef_7
  aux_sym_1693 : complexDistDef_13
  aux_sym_9463 : derivDef_8
  extend : AuxNs289
  aux_sym_4316 : AuxNs5779
  aux_sym_3090 : idealDef_52
  resolution : auxDef_103
  principal : aux_sym_72
  aux_sym_4353 : schemeDef_126
  aux_sym_7986 : complexDef_77
  aux_sym_5028 : AuxNs2882
  aux_sym_10591 : auxDef_868
  aux_sym_8161 : derivationMvpolyPolyDef_3
  aux_sym_1015 : mvpolyPolyComplexDef_46
  aux_sym_6648 : mvpolyPolyLinIndepDef_3
  aux_sym_8731 : linIndepDef_3
  aux_sym_8483 : mvpolyPolyLinIndepDef_2
  aux_sym_1444 : LangVojtaGeneratedInternal
  component : auxDef_128

structure AuxNs5867 : Prop where
  aux_sym_6213 : auxDef_5419
  aux_sym_7485 : AuxNs2117
  aux_sym_6879 : auxDef_11177
  aux_sym_6352 : auxDef_12784
  aux_sym_1284 : auxDef_10270
  aux_sym_1956 : auxDef_10263
  aux_sym_9671 : auxDef_10649
  regular : auxDef_4578
  rescale : AuxNs2077
  aux_sym_2098 : AuxNs2236
  aux_sym_3912 : auxDef_12747
  flow : auxDef_12736
  families : AuxNs6444
  aux_sym_1910 : AuxNs3546
  aux_sym_1084 : auxDef_9409
  aux_sym_8815 : auxDef_6958
  aux_sym_8838 : AuxNs662
  aux_sym_6441 : auxDef_11873
  aux_sym_5269 : auxDef_13480
  aux_sym_10345 : auxDef_1795
  aux_sym_3224 : auxDef_13354
  aux_sym_2074 : AuxNs3153
  aux_sym_1623 : auxDef_11256
  aux_sym_6250 : auxDef_8439
  aux_sym_5960 : auxDef_6532
  aux_sym_8577 : submoduleDef_27
  aux_sym_846 : auxDef_5159
  aux_sym_5462 : auxDef_12807
  aux_sym_3808 : auxDef_4362
  aux_sym_2673 : auxDef_10792
  aux_sym_2219 : auxDef_8565
  aux_sym_7831 : AuxNs4548
  aux_sym_8106 : auxDef_13112
  aux_sym_6796 : auxDef_1443
  aux_sym_8991 : auxDef_11255

theorem aux_lem_11647 (i : AuxStruct276) (s : AuxNs5867) : mvpolyComplexAevalDef_3 ∧ intermediateFieldMvpolyComplexDef_5 := by
  have aux_sym_6213 : auxDef_3803 := s.aux_sym_6213 i.aux_sym_3381 i.aux_sym_2573
  have aux_sym_7485 : AuxNs4333 := s.aux_sym_7485 i.aux_sym_5244 i.aux_sym_3381 i.aux_sym_2573 aux_sym_6213
  have aux_sym_6879 : aux_decl_748 := s.aux_sym_6879 i.aux_sym_5244 i.aux_sym_8450 i.aux_sym_3381 i.aux_sym_2573
  have aux_sym_6352 : integralComplexDerivDef := s.aux_sym_6352 i.aux_sym_3381 aux_sym_6879
  have aux_sym_1284 : complexDistDef_28 := s.aux_sym_1284 i.aux_sym_8148 i.idempotent
  have aux_sym_1956 : auxDef_13867 := s.aux_sym_1956 i.aux_sym_2573 aux_sym_6213
  have aux_sym_9671 : auxDef_12613 := s.aux_sym_9671 i.aux_sym_1723 i.aux_sym_3381 i.aux_sym_2573 i.aux_sym_462 aux_sym_6213
    aux_sym_6879 aux_sym_6352 aux_sym_1284 aux_sym_1956
  have regular : AuxNs315 := s.regular i.aux_sym_3381 i.aux_sym_462 aux_sym_6352
  have rescale : AuxNs2077 := s.rescale
  have aux_sym_2098 : AuxNs5881 := s.aux_sym_2098 i.aux_sym_3381 i.aux_sym_2573 aux_sym_6213 aux_sym_6879
  have aux_sym_3912 : integralComplexDistDef_3 := s.aux_sym_3912 i.aux_sym_5244 i.aux_sym_8450 i.aux_sym_3381 i.aux_sym_2573 i.aux_sym_6149 i.aux_sym_6303
    aux_sym_6213 aux_sym_6879 aux_sym_2098
  have flow : aux_decl_37 := s.flow i.aux_sym_2573
  have families : complexDistDef_7 := s.families flow
  have aux_sym_1910 : eventuallyNhdsDef_4 := s.aux_sym_1910 i.aux_sym_8450 i.aux_sym_3381 i.aux_sym_2573
    aux_sym_6879
  have aux_sym_1084 : auxDef_1333 := s.aux_sym_1084 i.aux_sym_5244 i.aux_sym_8450 i.aux_sym_3381 i.aux_sym_2573
    i.aux_sym_9968 i.aux_sym_8276 i.aux_sym_10498 aux_sym_6213 aux_sym_6879 rescale aux_sym_3912 families aux_sym_1910
  have aux_sym_8815 : auxDef_9870 := s.aux_sym_8815 i.aux_sym_3381 i.aux_sym_1693 aux_sym_6352 aux_sym_1284 aux_sym_9671 regular
    aux_sym_1084
  have aux_sym_8838 : complexEventuallyNhdsDef_28 := s.aux_sym_8838 i.aux_sym_3381 i.aux_sym_2573 aux_sym_6213 aux_sym_6879
  have aux_sym_6441 : auxDef_2125 := s.aux_sym_6441 i.aux_sym_5244 i.aux_sym_3381 i.aux_sym_2573 i.aux_sym_9463 aux_sym_6879 aux_sym_8838
  have aux_sym_5269 : eventuallyNhdsDef_2 := s.aux_sym_5269 i.aux_sym_5244 i.aux_sym_3381 i.aux_sym_2573 aux_sym_6879 aux_sym_8838 aux_sym_6441
  have aux_sym_10345 : complexEventuallyNhdsDef_23 := s.aux_sym_10345 i.aux_sym_5244 i.aux_sym_3381 i.aux_sym_2573 i.extend aux_sym_6879
    aux_sym_8838 aux_sym_5269
  have aux_sym_3224 : AuxNs2259 := s.aux_sym_3224 i.aux_sym_3381 i.aux_sym_2573
  have aux_sym_2074 : mvpolyComplexNormDef_8 := s.aux_sym_2074 i.aux_sym_5244 i.aux_sym_8450 i.aux_sym_3381 aux_sym_6213
  have aux_sym_1623 : mvpolyComplexEventuallyDef_11 := s.aux_sym_1623 i.aux_sym_1723 i.aux_sym_3381 i.aux_sym_4316 aux_sym_6213
    aux_sym_7485 aux_sym_8838 aux_sym_8815 aux_sym_10345
  have aux_sym_6250 : schemeDef_163 := s.aux_sym_6250 i.aux_sym_3090
  have aux_sym_5960 : AuxNs6543 := s.aux_sym_5960 i.resolution i.principal i.aux_sym_4353 aux_sym_6250
  have aux_sym_8577 : submoduleDef_27 := s.aux_sym_8577
  have aux_sym_846 : auxDef_5159 := s.aux_sym_846
  have aux_sym_5462 : mvpolyComplexAevalDef_9 := s.aux_sym_5462 i.aux_sym_2573 i.aux_sym_7986 aux_sym_8577 aux_sym_846
  have aux_sym_3808 : derivationMvpolyLinearMapDef_2 := s.aux_sym_3808 i.aux_sym_5028
  have aux_sym_2673 : derivationMvpolyComplexDef := s.aux_sym_2673 i.aux_sym_3381 i.aux_sym_2573 i.aux_sym_4316 i.aux_sym_10591
    i.aux_sym_8161 i.aux_sym_1015
  have aux_sym_2219 : mvpolyComplexEvalDef_2 := s.aux_sym_2219 i.aux_sym_1015 aux_sym_2074
  have aux_sym_7831 : AuxNs279 := s.aux_sym_7831 i.aux_sym_6648
  have aux_sym_8106 : auxDef_6821 := s.aux_sym_8106 i.aux_sym_8731 i.aux_sym_8483 aux_sym_1623
    aux_sym_2673 aux_sym_2219 aux_sym_7831
  have aux_sym_6796 : mvpolyComplexAevalDef_3 := s.aux_sym_6796 aux_sym_3224 aux_sym_5960 aux_sym_5462 aux_sym_3808
    aux_sym_8106
  have aux_sym_8991 : intermediateFieldMvpolyComplexDef_5 := s.aux_sym_8991 i.aux_sym_1444 i.component aux_sym_6796
  exact ⟨aux_sym_6796, aux_sym_8991⟩

end aux_sym_5167.AuxNs5459.AuxNs376
