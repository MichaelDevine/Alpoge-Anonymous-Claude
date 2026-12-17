import Proofs.Measure.MeasurableMeasureIntegrable48

namespace aux_sym_5167.aux_sym_7962.AuxNs289
open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

structure AuxStruct41 : Prop where
  aux_sym_3547 : matrixComplexAnalyticDef_2
  aux_sym_5811 : AuxNs2591
  first : ComplexDerivNormStruct
  second : AuxNs1732

structure AuxStruct154 : Prop extends AuxStruct41 where
  germ : auxDef_13218
  mass : auxDef_4971
  form : aux_decl_748

def auxDef_9125 : Prop := ComplexDerivNormStruct → AuxNs1732

def auxDef_4080 : Prop := AuxStruct41 → integralComplexNormDef → integrableIntegralComplexDef_3

def auxDef_6407 : Prop := AuxStruct41 → integrableIntegralComplexDef_3 → measureIntegrableIntegralDef

def auxDef_7267 : Prop := AuxStruct41 → AuxNs4213

def auxDef_497 : Prop := AuxStruct41 → AuxNs4213 → compactExpDef

def auxDef_11291 : Prop := AuxStruct41 → AuxNs5542

def auxDef_9653 : Prop := AuxStruct41 → complexAnalyticDerivDef_10

def auxDef_8370 : Prop := AuxStruct41 → AuxNs200

def auxDef_13719 : Prop := AuxStruct41 → mvpolyComplexCompactDef

def AuxNs4835 : Prop := AuxStruct41 → auxDef_7521

def auxDef_6754 : Prop := AuxStruct41 → auxDef_13218

def auxDef_11023 : Prop := auxDef_13218 → auxDef_4971

def auxDef_11177 : Prop := AuxStruct41 → auxDef_13218 → aux_decl_748

def auxDef_7039 : Prop := AuxStruct154 → sumDef_8 → measureIntegrableIntegralDef → measurableIntegrableIntegralDef_2

def auxDef_797 : Prop := AuxStruct154 → AuxNs4457 → auxDef_8624

def auxDef_12554 : Prop := AuxStruct154 → compactExpDef → auxDef_8624 → measurableIntegrableIntegralDef_2 → auxDef_7521 → measurableIntegrableIntegralDef

def auxDef_7663 : Prop := AuxStruct154 → auxDef_14225 → measurableIntegralComplexDef

def auxDef_4578 : Prop := AuxStruct154 → measureIntegralComplexDef_2 → AuxNs315

def auxDef_3917 : Prop := AuxStruct154 → AuxNs5542 → measurableIntegrableIntegralDef → measurableIntegralComplexDef → AuxNs315 → auxDef_803

def AuxNs4119 : Prop := AuxStruct154 → nnrealDef_178 → complexDef_281

def auxDef_9804 : Prop := AuxStruct154 → nnrealDef_178 → AuxNs200 → complexAnalyticDerivDef_10 → AuxNs10

def auxDef_13395 : Prop := AuxStruct154 → nnrealDef_178 → complexAnalyticDerivDef_10 → AuxNs10 → auxDef_803 → measurableIntegralComplexDef_6

def auxDef_13408 : Prop := AuxStruct154 → nnrealDef_178 → complexAnalyticDerivDef_10 → complexDef_281 → measurableIntegralComplexDef_6 → measurableIntegralComplexDef_7

def auxDef_5067 : Prop := AuxStruct154 → AuxNs385 → AuxNs443

def auxDef_9397 : Prop := AuxStruct154 → AuxNs443 → AuxNs370

def auxDef_3837 : Prop := AuxStruct154 → mvpolyComplexCompactDef → measurableIntegralComplexDef_7 → AuxNs370 → measurableIntegralMvpolyDef

def auxDef_9354 : Prop := auxDef_13218 → mvpolyComplexDerivDef_4 → AuxNs1467 → aux_sym_956

def auxDef_11314 : Prop := nnrealDef_178 → measurableComplexEnnrealDef

def auxDef_5090 : Prop := AuxStruct154 → nnrealDef_178 → complexAnalyticDerivDef_10 → complexNormExpDef → aux_sym_956 → measurableComplexEnnrealDef → measurableIntegralMvpolyDef →
    AuxNs447

def auxDef_1090 : Prop := nnrealDef_178 → auxDef_13762 → AuxNs447 → auxDef_8153

structure AuxNs5867 : Prop where
  aux_sym_9881 : ComplexDerivNormStruct
  aux_sym_6862 : auxDef_9125
  aux_sym_7841 : auxDef_4080
  aux_sym_6460 : auxDef_6407
  partition : sumDef_8
  aux_sym_10216 : auxDef_7267
  aux_sym_2447 : auxDef_497
  aux_sym_10789 : auxDef_11291
  aux_sym_8632 : auxDef_9653
  cut : auxDef_8370
  aux_sym_2434 : auxDef_13719
  aux_sym_8456 : nnrealDef_178
  density : complexNormExpDef
  project : AuxNs4457
  aux_sym_5388 : auxDef_14225
  diagonal : AuxNs385
  aux_sym_6090 : AuxNs4835
  aux_sym_5543 : auxDef_6754
  aux_sym_2885 : auxDef_11023
  aux_sym_6879 : auxDef_11177
  aux_sym_3212 : auxDef_7039
  decompose : auxDef_797
  aux_sym_10942 : auxDef_12554
  aux_sym_6137 : auxDef_7663
  regular : auxDef_4578
  aux_sym_10994 : auxDef_3917
  aux_sym_456 : AuxNs4119
  aux_sym_5549 : auxDef_9804
  aux_sym_5733 : auxDef_13395
  aux_sym_5437 : auxDef_13408
  aux_sym_2253 : auxDef_5067
  limit : auxDef_9397
  aux_sym_813 : auxDef_3837
  aux_sym_8699 : auxDef_9354
  aux_sym_10623 : auxDef_11314
  extension : auxDef_5090
  aux_sym_8431 : auxDef_1090

theorem AuxNs5867.top (s : AuxNs5867) (aux_sym_5244 : matrixComplexAnalyticDef_2) (aux_sym_1723 : AuxNs2591)
    (aux_sym_4432 : integralComplexNormDef) (aux_sym_558 : measureIntegralComplexDef_2) (aux_sym_4492 : mvpolyComplexDerivDef_4) (aux_sym_7687 : AuxNs1467)
    (aux_sym_854 : auxDef_13762) : AuxNs447 ∧ auxDef_8153 := by
  have aux_sym_9881 : ComplexDerivNormStruct := s.aux_sym_9881
  have aux_sym_6862 : AuxNs1732 := s.aux_sym_6862 aux_sym_9881
  have aux_sym_6199 : AuxStruct41 := ⟨aux_sym_5244, aux_sym_1723, aux_sym_9881, aux_sym_6862⟩
  have aux_sym_7841 : integrableIntegralComplexDef_3 := s.aux_sym_7841 aux_sym_6199 aux_sym_4432
  have aux_sym_6460 : measureIntegrableIntegralDef := s.aux_sym_6460 aux_sym_6199 aux_sym_7841
  have partition : sumDef_8 := s.partition
  have aux_sym_10216 : AuxNs4213 := s.aux_sym_10216 aux_sym_6199
  have aux_sym_2447 : compactExpDef := s.aux_sym_2447 aux_sym_6199 aux_sym_10216
  have aux_sym_10789 : AuxNs5542 := s.aux_sym_10789 aux_sym_6199
  have aux_sym_8632 : complexAnalyticDerivDef_10 := s.aux_sym_8632 aux_sym_6199
  have cut : AuxNs200 := s.cut aux_sym_6199
  have aux_sym_2434 : mvpolyComplexCompactDef := s.aux_sym_2434 aux_sym_6199
  have aux_sym_8456 : nnrealDef_178 := s.aux_sym_8456
  have density : complexNormExpDef := s.density
  have project : AuxNs4457 := s.project
  have aux_sym_5388 : auxDef_14225 := s.aux_sym_5388
  have diagonal : AuxNs385 := s.diagonal
  have aux_sym_6090 : auxDef_7521 := s.aux_sym_6090 aux_sym_6199
  have aux_sym_5543 : auxDef_13218 := s.aux_sym_5543 aux_sym_6199
  have aux_sym_2885 : auxDef_4971 := s.aux_sym_2885 aux_sym_5543
  have aux_sym_6879 : aux_decl_748 := s.aux_sym_6879 aux_sym_6199 aux_sym_5543
  have h_step_12630 : AuxStruct154 := ⟨aux_sym_6199, aux_sym_5543, aux_sym_2885, aux_sym_6879⟩
  have aux_sym_3212 : measurableIntegrableIntegralDef_2 := s.aux_sym_3212 h_step_12630 partition aux_sym_6460
  have decompose : auxDef_8624 := s.decompose h_step_12630 project
  have aux_sym_10942 : measurableIntegrableIntegralDef := s.aux_sym_10942
    h_step_12630 aux_sym_2447 decompose aux_sym_3212 aux_sym_6090
  have aux_sym_6137 : measurableIntegralComplexDef := s.aux_sym_6137 h_step_12630 aux_sym_5388
  have regular : AuxNs315 := s.regular h_step_12630 aux_sym_558
  have aux_sym_10994 : auxDef_803 := s.aux_sym_10994
    h_step_12630 aux_sym_10789 aux_sym_10942 aux_sym_6137 regular
  have aux_sym_456 : complexDef_281 := s.aux_sym_456 h_step_12630 aux_sym_8456
  have aux_sym_5549 : AuxNs10 := s.aux_sym_5549 h_step_12630 aux_sym_8456 cut aux_sym_8632
  have aux_sym_5733 : measurableIntegralComplexDef_6 := s.aux_sym_5733
    h_step_12630 aux_sym_8456 aux_sym_8632 aux_sym_5549 aux_sym_10994
  have aux_sym_5437 : measurableIntegralComplexDef_7 := s.aux_sym_5437
    h_step_12630 aux_sym_8456 aux_sym_8632 aux_sym_456 aux_sym_5733
  have aux_sym_2253 : AuxNs443 := s.aux_sym_2253 h_step_12630 diagonal
  have limit : AuxNs370 := s.limit h_step_12630 aux_sym_2253
  have aux_sym_813 : measurableIntegralMvpolyDef := s.aux_sym_813 h_step_12630 aux_sym_2434 aux_sym_5437 limit
  have aux_sym_8699 : aux_sym_956 := s.aux_sym_8699 aux_sym_5543 aux_sym_4492 aux_sym_7687
  have aux_sym_10623 : measurableComplexEnnrealDef := s.aux_sym_10623 aux_sym_8456
  have extension : AuxNs447 := s.extension
    h_step_12630 aux_sym_8456 aux_sym_8632 density aux_sym_8699 aux_sym_10623 aux_sym_813
  have aux_sym_8431 : auxDef_8153 := s.aux_sym_8431 aux_sym_8456 aux_sym_854 extension
  exact ⟨extension, aux_sym_8431⟩

end aux_sym_5167.aux_sym_7962.AuxNs289
