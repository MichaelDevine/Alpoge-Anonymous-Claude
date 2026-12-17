import Proofs.Convex.ConvexIntegralComplex

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open Order aux_sym_279

def auxDef_4217 : Prop := AuxNs263 → continuousDef_12

def auxDef_12604 : Prop := AuxNs263 → complexContinuousSumDef → integralComplexDerivDef_11 → integralComplexDerivDef_3

def auxDef_10210 : Prop := AuxNs263 → complexContinuousSumDef → integralComplexDerivDef_6 → integralComplexDerivDef_3 → complexEventuallyNhdsDef_20

def auxDef_10441 : Prop := AuxNs263 → convexMvpolyPolyDef → AuxStruct2 → complexLogDef → complexContinuousSumDef → finsetDef_166 → complexEventuallyNhdsDef_20 → complexOptionSumDef_5

def auxDef_14204 : Prop := AuxNs263 → complexDef_460 → auxDef_134 → complexOptionSumDef_5 → complexDef_21

def auxDef_14279 : Prop := AuxNs263 → AuxNs1607 → auxDef_5269 → Order.AuxNs370 → AuxNs3762 → complexFrequentlyFilterDef_2

def auxDef_5683 : Prop := AuxNs263 → convexMvpolyEventuallyDef → AuxNs4317 → AuxNs3762 → continuousDef_12 → complexDef_21 → complexFrequentlyFilterDef_2 → auxDef_7614

def auxDef_2320 : Prop := AuxNs263 → continuousDef_12 → auxDef_7180

def auxDef_8104 : Prop := nhdsDef_3 → complexContinuousDistDef_3 → convexComplexEventuallyDef

def auxDef_2448 : Prop := convexComplexEventuallyDef → complexContinuousDef → convexComplexDerivDef

def auxDef_12149 : Prop := AuxNs263 → continuousDef_12 → complexSumProdDef_2

def auxDef_9920 : Prop := AuxNs263 → continuousDef_12 → complexFrequentlyNhdsDef

def auxDef_2798 : Prop := convexComplexDerivDef → complexSumProdDef_2 → distProdDef

def auxDef_8306 : Prop := AuxNs3762 → complexSumProdDef_2 → complexFrequentlyNhdsDef → distProdDef → prodDef_14

def auxDef_2309 : Prop := AuxNs263 → measureComplexNhdsDef → complexContinuousDistDef_4 → AuxNs3762 → convexComplexDerivDef → complexSumProdDef_2 → continuousProdDef

structure AuxNs5867 : Prop where
  aux_sym_6226 : AuxNs3762
  aux_sym_6718 : auxDef_4217
  aux_sym_5518 : auxDef_12604
  aux_sym_8245 : auxDef_10210
  aux_sym_4318 : auxDef_10441
  aux_sym_9209 : auxDef_14204
  aux_sym_8318 : auxDef_14279
  aux_sym_1363 : auxDef_5683
  aux_sym_9158 : auxDef_2320
  aux_sym_7171 : complexContinuousDistDef_3
  aux_sym_6322 : auxDef_8104
  aux_sym_1866 : complexContinuousDef
  aux_sym_1915 : auxDef_2448
  aux_sym_10410 : auxDef_12149
  aux_sym_3858 : auxDef_9920
  aux_sym_2700 : auxDef_2798
  aux_sym_2386 : auxDef_8306
  aux_sym_10501 : auxDef_2309

structure AuxStruct169 : Prop where
  level : AuxNs3762
  aux_sym_8474 : continuousDef_12
  bound : auxDef_7614
  fld_2996 : auxDef_7180
  aux_sym_9253 : prodDef_14
  aux_sym_889 : continuousProdDef
  fld_749 : convexComplexEventuallyDef
  family : complexContinuousDef

theorem aux_lem_32461 (aux_sym_8186 : AuxNs263) (o : Order.AuxNs5867) (h_step_41302 : measureComplexNhdsDef) (h_step_38778 : complexContinuousDistDef_4)
    (h : AuxNs5867) : AuxStruct169 := by
  have aux_sym_10906 : Order.nhdsDef_3 := o.aux_sym_10906
  have aux_sym_7759 : Order.complexDerivNormDef_12 := o.aux_sym_7759
  have aux_sym_4393 : Order.complexAnalyticInnerProdDef := o.aux_sym_4393
  have aux_sym_8127 : Order.complexDerivNormDef_9 := o.aux_sym_8127 aux_sym_7759 aux_sym_4393
  have aux_sym_3520 : Order.complexNormFinsetDef_2 := o.aux_sym_3520
  have aux_sym_9972 : Order.complexDerivNormDef_14 := o.aux_sym_9972 aux_sym_8127 aux_sym_3520
  have aux_sym_10259 : Order.integrableIntegralComplexDef_2 := o.aux_sym_10259 aux_sym_8186
  have aux_sym_2282 : Order.complexDerivEventuallyDef_2 := o.aux_sym_2282
  have mass : Order.AuxNs2470 := o.mass aux_sym_10259 aux_sym_2282
  have aux_sym_945 : Order.integrableComplexFrequentlyDef := o.aux_sym_945
  have aux_sym_10775 : Order.finsetDef_166 := o.aux_sym_10775 aux_sym_10259 mass aux_sym_945
  have aux_sym_5509 : Order.auxDef_9808 := o.aux_sym_5509
  have partition : Order.sumDef_8 := o.partition
  have aux_sym_3729 : Order.complexDerivTendstoDef_2 := o.aux_sym_3729 aux_sym_8186
  have aux_sym_3571 : Order.measurableMeasureIntegralDef_4 := o.aux_sym_3571
  have aux_sym_5304 : Order.convexMvpolyEventuallyDef := o.aux_sym_5304 aux_sym_8186
  have aux_sym_1300 : Order.AuxNs1607 := o.aux_sym_1300 aux_sym_8186
  have aux_sym_7967 : Order.auxDef_5269 := o.aux_sym_7967 aux_sym_8186 aux_sym_3571
  have limit : Order.AuxNs370 := o.limit aux_sym_8186 aux_sym_5304 aux_sym_3729
  have aux_sym_7162 : Order.AuxNs4317 := o.aux_sym_7162 aux_sym_8186 aux_sym_5304
  have aux_sym_7460 : Order.convexMvpolyPolyDef := o.aux_sym_7460 aux_sym_8186 aux_sym_5304
  have aux_sym_7423 : Order.complexDef_460 := o.aux_sym_7423 aux_sym_8186 aux_sym_7460 aux_sym_7759 aux_sym_5509
  have shrink : Order.auxDef_134 := o.shrink aux_sym_8186
  have gauge : Order.AuxStruct2 := o.gauge aux_sym_8186 aux_sym_7460 aux_sym_9972 partition
  have connection : Order.complexLogDef := o.connection aux_sym_7460 aux_sym_9972
  have aux_sym_9677 : Order.complexContinuousSumDef := o.aux_sym_9677 aux_sym_8186 aux_sym_7460
  have aux_sym_2420 : Order.integralComplexDerivDef_11 := o.aux_sym_2420 aux_sym_8186 aux_sym_7460 aux_sym_9677
  have aux_sym_8183 : Order.integralComplexDerivDef_6 := o.aux_sym_8183
  have aux_sym_6226 : AuxNs3762 := h.aux_sym_6226
  have aux_sym_6718 : continuousDef_12 := h.aux_sym_6718 aux_sym_8186
  have aux_sym_5518 : integralComplexDerivDef_3 := h.aux_sym_5518 aux_sym_8186 aux_sym_9677 aux_sym_2420
  have aux_sym_8245 : complexEventuallyNhdsDef_20 := h.aux_sym_8245 aux_sym_8186 aux_sym_9677 aux_sym_8183 aux_sym_5518
  have aux_sym_4318 : complexOptionSumDef_5 := h.aux_sym_4318 aux_sym_8186 aux_sym_7460 gauge connection aux_sym_9677 aux_sym_10775 aux_sym_8245
  have aux_sym_9209 : complexDef_21 := h.aux_sym_9209 aux_sym_8186 aux_sym_7423 shrink aux_sym_4318
  have aux_sym_8318 : complexFrequentlyFilterDef_2 := h.aux_sym_8318 aux_sym_8186 aux_sym_1300 aux_sym_7967 limit aux_sym_6226
  have aux_sym_1363 : auxDef_7614 := h.aux_sym_1363 aux_sym_8186 aux_sym_5304 aux_sym_7162 aux_sym_6226 aux_sym_6718 aux_sym_9209 aux_sym_8318
  have aux_sym_9158 : auxDef_7180 := h.aux_sym_9158 aux_sym_8186 aux_sym_6718
  have aux_sym_7171 : complexContinuousDistDef_3 := h.aux_sym_7171
  have aux_sym_6322 : convexComplexEventuallyDef := h.aux_sym_6322 aux_sym_10906 aux_sym_7171
  have aux_sym_1866 : complexContinuousDef := h.aux_sym_1866
  have aux_sym_1915 : convexComplexDerivDef := h.aux_sym_1915 aux_sym_6322 aux_sym_1866
  have aux_sym_10410 : complexSumProdDef_2 := h.aux_sym_10410 aux_sym_8186 aux_sym_6718
  have aux_sym_3858 : complexFrequentlyNhdsDef := h.aux_sym_3858 aux_sym_8186 aux_sym_6718
  have aux_sym_2700 : distProdDef := h.aux_sym_2700 aux_sym_1915 aux_sym_10410
  have aux_sym_2386 : prodDef_14 := h.aux_sym_2386 aux_sym_6226 aux_sym_10410 aux_sym_3858 aux_sym_2700
  have aux_sym_10501 : continuousProdDef := h.aux_sym_10501 aux_sym_8186 h_step_41302 h_step_38778 aux_sym_6226 aux_sym_1915 aux_sym_10410
  exact ⟨aux_sym_6226, aux_sym_6718, aux_sym_1363, aux_sym_9158, aux_sym_2386, aux_sym_10501, aux_sym_6322, aux_sym_1866⟩

end aux_sym_5167.aux_sym_7962.AuxNs896
