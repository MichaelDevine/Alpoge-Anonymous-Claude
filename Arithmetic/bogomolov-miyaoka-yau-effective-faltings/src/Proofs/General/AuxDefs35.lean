import Proofs.Measure.MeasurableMeasureIntegral56

namespace aux_sym_5167.AuxNs2369

structure AuxStruct184 : Prop extends AuxStruct230, AuxStruct211 where
  fld_538 : finrankDef_72
  aux_sym_597 : AuxNs5088

theorem AuxNs3945.aux_lem_293 (s : AuxNs3945) (b : AuxStruct230) : AuxStruct184 := ⟨b, s.top b, s.fld_2173 b, s.fld_168 b⟩

def auxDef_8649 : Prop := AuxStruct184 → AuxNs364
def auxDef_10819 : Prop := AuxStruct184 → AuxNs364 → AuxNs5779
def auxDef_11153 : Prop := AuxStruct184 → AuxNs5779 → ringHomComplexDef_60
def auxDef_9868 : Prop := AuxStruct184 → numberFieldRingHomComplexDef_9
def auxDef_8024 : Prop := AuxStruct184 → auxDef_2810
def auxDef_4602 : Prop := AuxStruct184 → AuxNs423
def auxDef_1345 : Prop := AuxStruct184 → ringHomComplexDef_60 → AuxNs423 → ringHomComplexDef_25
def auxDef_5206 : Prop := AuxStruct184 → auxDef_2810 → AuxNs423 → auxDef_9860
def auxDef_10290 : Prop := AuxStruct184 → auxDef_2810 → subalgebraDef_4
def auxDef_2271 : Prop := AuxStruct184 → auxDef_2810 → AuxNs423 → subalgebraDef_4 → AuxNs2595
def auxDef_6828 : Prop := AuxStruct184 → auxDef_2810 → AuxNs423 → subalgebraDef_4 → AuxNs2595 → algHomDef_57
def auxDef_10786 : Prop := AuxStruct184 → algHomCoeffDef_3
def auxDef_6440 : Prop := AuxStruct184 → algHomDef_157
def auxDef_540 : Prop := AuxStruct184 → algHomDef_157 → laurentAlgHomDef_17
def auxDef_2979 : Prop := AuxStruct184 → intermediateFieldRingHomAlgHomDef_6
def auxDef_551 : Prop := AuxStruct184 → cardDef_137
def auxDef_7981 : Prop := AuxStruct184 → ringHomComplexDef_60 → numberFieldRingHomComplexDef_9 → auxDef_2810 → algHomCoeffDef_3 → numberFieldRingHomComplexDef_8
def auxDef_13517 : Prop := AuxStruct184 → laurentAlgHomDef_17 → intermediateFieldRingHomAlgHomDef_6 → cardDef_137 → algHomDef_38
def auxDef_3348 : Prop := AuxStruct184 → numberFieldRingHomComplexDef_9 → AuxNs423 → ringHomComplexDef_25 → auxDef_9860 → algHomDef_57 →
  algHomCoeffDef_3 → numberFieldAlgHomDef_12
def auxDef_11632 : Prop := AuxStruct184 → cardDef_137 → algHomDef_38 → numberFieldAlgHomDef_12 → auxDef_3455

structure AuxNs5238 : Prop where
  fld_1299 : auxDef_8649
  fld_2321 : auxDef_10819
  fld_2194 : auxDef_11153
  fld_2948 : auxDef_9868
  fld_2779 : auxDef_8024
  fld_2881 : auxDef_4602
  fld_2259 : auxDef_1345
  fld_768 : auxDef_5206
  fld_2391 : auxDef_10290
  fld_1981 : auxDef_2271
  fld_84 : auxDef_6828
  fld_2358 : auxDef_10786
  fld_280 : auxDef_6440
  fld_2232 : auxDef_540
  fld_881 : auxDef_2979
  fld_1724 : auxDef_551
  fld_575 : auxDef_7981
  fld_1868 : auxDef_13517
  fld_1010 : auxDef_3348
  fld_2400 : auxDef_11632

structure AuxStruct197 : Prop where
  aux_sym_5158 : numberFieldRingHomComplexDef_8
  aux_sym_9413 : algHomDef_38
  aux_sym_2377 : numberFieldAlgHomDef_12
  fld_2923 : auxDef_3455
  fld_705 : cardDef_137

theorem AuxNs5238.top (s : AuxNs5238) (b : AuxStruct184) : AuxStruct197 :=
  have branch' := s.fld_1299 b
  have h_step_18187 := s.fld_2321 b branch'
  have h_step_2936 := s.fld_2194 b h_step_18187
  have h_step_31474 := s.fld_2948 b
  have h_step_21757 := s.fld_2779 b
  have aux_sym_3561 := s.fld_2881 b
  have h_step_3959 := s.fld_2259 b h_step_2936 aux_sym_3561
  have h_step_37868 := s.fld_768 b h_step_21757 aux_sym_3561
  have h_step_48829 := s.fld_2391 b h_step_21757
  have h_step_5547 := s.fld_1981 b h_step_21757 aux_sym_3561 h_step_48829
  have h_step_33563 := s.fld_84 b h_step_21757 aux_sym_3561 h_step_48829 h_step_5547
  have h_step_13183 := s.fld_2358 b
  have h_step_20428 := s.fld_280 b
  have h_step_28691 := s.fld_2232 b h_step_20428
  have h_step_46484 := s.fld_881 b
  have h_step_50865 := s.fld_1724 b
  have h_step_28223 := s.fld_575 b h_step_2936 h_step_31474 h_step_21757 h_step_13183
  have h_step_55681 := s.fld_1868 b h_step_28691 h_step_46484 h_step_50865
  have h_step_51385 := s.fld_1010 b h_step_31474 aux_sym_3561 h_step_3959 h_step_37868 h_step_33563
    h_step_13183
  have h_step_782 := s.fld_2400 b h_step_50865 h_step_55681 h_step_51385
  ⟨h_step_28223, h_step_55681, h_step_51385, h_step_782, h_step_50865⟩

end aux_sym_5167.AuxNs2369
