import Proofs.Polynomial.PolyComplexAnalytic3
import Proofs.General.AuxDefs44

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open Order AuxNs102 AuxNs896 AuxNs5779
open AuxNs3501 (AuxStruct191)

structure AuxNs6255 : Prop where
  aux_sym_3050 : AuxStruct327
  aux_sym_10906 : nhdsDef_3
  aux_sym_6177 : continuousDef_24
  aux_sym_1774 : polyComplexEventuallyDef_2
  aux_sym_6301 : auxDef_8737
  aux_sym_900 : AuxNs4590
  aux_sym_8283 : complexContinuousNormDef_3
  aux_sym_6138 : complexAnalyticEventuallyDef_20
  nested : complexAnalyticEventuallyDef_17
  aux_sym_10737 : aux_decl_857
  aux_sym_4124 : auxDef_7911
  aux_sym_7662 : auxDef_5234
  aux_sym_6109 : auxDef_1866
  aux_sym_1261 : continuousDef_16
  aux_sym_3278 : continuousDef_2
  aux_sym_5887 : auxDef_8011
  aux_sym_8824 : nhdsFinsetCardDef
  aux_sym_3603 : complexEventuallyNhdsDef_24
  aux_sym_6322 : convexComplexEventuallyDef
  aux_sym_1866 : complexContinuousDef

def auxDef_10569 : Prop := AuxNs6255 → complexProdDef_5

def auxDef_7422 : Prop := AuxNs6255 → complexNormDef_15

def auxDef_13171 : Prop := AuxNs6255 → eventuallyNhdsDef_3

def auxDef_10672 : Prop := AuxNs6255 → complexProdDef_5 → eventuallyNhdsDef_3 → auxDef_12098

def auxDef_3145 : Prop := AuxNs6255 → AuxStruct191 → complexProdDef_5 → continuousDef_26

def auxDef_4487 : Prop := AuxNs6255 → AuxStruct191 → eventuallyNhdsDef_3 → continuousDef_26 → eventuallyNhdsContinuousDef_2

def auxDef_13991 : Prop := AuxNs6255 → AuxStruct191 → continuousDef_26 → eventuallyNhdsContinuousDef_2 → auxDef_9955

def auxDef_9837 : Prop := AuxNs6255 → complexExpDef_9

def auxDef_4698 : Prop := AuxNs6255 → continuousDef_23

def auxDef_7051 : Prop := AuxNs6255 → auxDef_575

def auxDef_8625 : Prop := AuxNs6255 → eventuallyNhdsDef_3 → continuousDef_26 → auxDef_575 → auxDef_9484

def auxDef_2524 : Prop := AuxNs6255 → eventuallyNhdsDef_3 → auxDef_10117

def auxDef_6308 : Prop := AuxNs6255 → AuxStruct191 → auxDef_575 → auxDef_9484 → auxDef_10117 → auxDef_8877

def auxDef_1998 : Prop := AuxNs6255 → AuxStruct191 → continuousDef_26 → auxDef_575 → complexEventuallyNhdsDef_27

def auxDef_4376 : Prop := AuxNs6255 → complexNormDef_15 → continuousDef_26 → eventuallyNhdsContinuousDef_2 → complexExpDef_9 → continuousDef_23 → auxDef_575
    → auxDef_8877 → nhdsDef_5

def auxDef_5404 : Prop := AuxNs6255 → nhdsDef_5 → complexContinuousDef_2

def auxDef_11636 : Prop := AuxNs6255 → complexProdDef_5 → complexNormDef_15 → continuousDef_26 → complexExpDef_9 → continuousDef_23 → auxDef_575 →
    complexEventuallyNhdsDef_27 → complexAnalyticEventuallyDef_3

def auxDef_4031 : Prop := AuxNs6255 → AuxStruct191 → complexProdDef_5 → complexNormDef_15 → continuousDef_26 → complexExpDef_9 → auxDef_575 →
    auxDef_8877 → complexAnalyticEventuallyDef_9

def auxDef_11347 : Prop := AuxNs6255 → complexNormDef_15 → nhdsDef_5 → complexContinuousDef_2 → complexAnalyticEventuallyDef_3 → complexAnalyticEventuallyDef_9 → complexEventuallyNhdsDef_9

def auxDef_847 : Prop := AuxNs6255 → auxDef_12098 → auxDef_9955 → complexEventuallyNhdsDef_9 → continuousDef_20

structure AuxNs5867 : Prop where
  aux_sym_3071 : auxDef_10569
  aux_sym_1892 : auxDef_7422
  aux_sym_5951 : auxDef_13171
  aux_sym_3012 : auxDef_10672
  aux_sym_5397 : auxDef_3145
  aux_sym_4784 : auxDef_4487
  aux_sym_10953 : auxDef_13991
  aux_sym_1196 : auxDef_9837
  aux_sym_6524 : auxDef_4698
  aux_sym_5943 : auxDef_7051
  aux_sym_5658 : auxDef_8625
  aux_sym_4118 : auxDef_2524
  aux_sym_10265 : auxDef_6308
  aux_sym_8745 : auxDef_1998
  aux_sym_6551 : auxDef_4376
  aux_sym_6801 : auxDef_5404
  aux_sym_7335 : auxDef_11636
  aux_sym_3685 : auxDef_4031
  aux_sym_6398 : auxDef_11347
  aux_sym_10114 : auxDef_847

theorem AuxNs5867.top (h : AuxNs5867) (aux_sym_3265 : AuxNs6255) (aux_sym_8724 : AuxStruct191) : continuousDef_20 := by
  have aux_sym_3071 : complexProdDef_5 := h.aux_sym_3071 aux_sym_3265
  have aux_sym_1892 : complexNormDef_15 := h.aux_sym_1892 aux_sym_3265
  have aux_sym_5951 : eventuallyNhdsDef_3 := h.aux_sym_5951 aux_sym_3265
  have aux_sym_3012 : auxDef_12098 := h.aux_sym_3012 aux_sym_3265 aux_sym_3071 aux_sym_5951
  have aux_sym_5397 : continuousDef_26 := h.aux_sym_5397 aux_sym_3265 aux_sym_8724 aux_sym_3071
  have aux_sym_4784 : eventuallyNhdsContinuousDef_2 := h.aux_sym_4784 aux_sym_3265 aux_sym_8724 aux_sym_5951 aux_sym_5397
  have aux_sym_10953 : auxDef_9955 := h.aux_sym_10953 aux_sym_3265 aux_sym_8724 aux_sym_5397 aux_sym_4784
  have aux_sym_1196 : complexExpDef_9 := h.aux_sym_1196 aux_sym_3265
  have aux_sym_6524 : continuousDef_23 := h.aux_sym_6524 aux_sym_3265
  have aux_sym_5943 : auxDef_575 := h.aux_sym_5943 aux_sym_3265
  have aux_sym_5658 : auxDef_9484 := h.aux_sym_5658 aux_sym_3265 aux_sym_5951 aux_sym_5397 aux_sym_5943
  have aux_sym_4118 : auxDef_10117 := h.aux_sym_4118 aux_sym_3265 aux_sym_5951
  have aux_sym_10265 : auxDef_8877 := h.aux_sym_10265 aux_sym_3265 aux_sym_8724 aux_sym_5943 aux_sym_5658 aux_sym_4118
  have aux_sym_8745 : complexEventuallyNhdsDef_27 := h.aux_sym_8745 aux_sym_3265 aux_sym_8724 aux_sym_5397 aux_sym_5943
  have aux_sym_6551 : nhdsDef_5 := h.aux_sym_6551 aux_sym_3265 aux_sym_1892 aux_sym_5397 aux_sym_4784 aux_sym_1196
    aux_sym_6524 aux_sym_5943 aux_sym_10265
  have aux_sym_6801 : complexContinuousDef_2 := h.aux_sym_6801 aux_sym_3265 aux_sym_6551
  have aux_sym_7335 : complexAnalyticEventuallyDef_3 := h.aux_sym_7335 aux_sym_3265 aux_sym_3071 aux_sym_1892 aux_sym_5397 aux_sym_1196 aux_sym_6524
    aux_sym_5943 aux_sym_8745
  have aux_sym_3685 : complexAnalyticEventuallyDef_9 := h.aux_sym_3685 aux_sym_3265 aux_sym_8724 aux_sym_3071 aux_sym_1892 aux_sym_5397 aux_sym_1196 aux_sym_5943
    aux_sym_10265
  have aux_sym_6398 : complexEventuallyNhdsDef_9 := h.aux_sym_6398 aux_sym_3265 aux_sym_1892 aux_sym_6551 aux_sym_6801 aux_sym_7335 aux_sym_3685
  have aux_sym_10114 : continuousDef_20 := h.aux_sym_10114 aux_sym_3265 aux_sym_3012 aux_sym_10953 aux_sym_6398
  exact aux_sym_10114

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
