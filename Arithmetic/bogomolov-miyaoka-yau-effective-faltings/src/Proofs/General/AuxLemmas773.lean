import Proofs.LaurentSeries.LaurentLocalRingRingHomDefs

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
open AuxNs204 (AuxNs66)
open AuxNs5779 (polyComplexEventuallyDef_2 complexAnalyticEventuallyDef_20)

def auxDef_2497 : Prop := auxDef_13218 → ringHomComplexDef_14

def auxDef_7451 : Prop := polyComplexEventuallyDef_2 → complexAnalyticEventuallyDef_20 → auxDef_13218 → ringHomAlgHomDef_73

def auxDef_10419 : Prop := AuxNs66 → laurentRingHomFinsetDef

def auxDef_8938 : Prop := AuxNs66 → auxDef_13218 → AuxNs6801 → laurentRingHomFinsetDef → auxDef_4072

def auxDef_4193 : Prop := AuxNs66 → ringHomAlgHomDef_73 → ringHomDef_62

def auxDef_11298 : Prop := AuxNs66 → ringHomDef_62 → AuxNs5246

def auxDef_99 : Prop := AuxNs5246 → AuxNs32

def auxDef_8425 : Prop := AuxNs66 → ringHomComplexDef_69

def auxDef_7232 : Prop := AuxNs66 → ringHomComplexDef_61

def auxDef_2098 : Prop := continuousDef_12 → AuxNs66 → auxDef_13295 → auxDef_13218 → ringHomComplexDef_14 → auxDef_4072 → ringHomDef_62 → AuxNs5246 → AuxNs32 → ringHomComplexDef_69 → ringHomComplexDef_61 → ringHomComplexDef_32

structure AuxNs5867 : Prop where
  aux_sym_2676 : auxDef_13295
  aux_sym_5543 : auxDef_13218
  aux_sym_4659 : auxDef_2497
  aux_sym_3697 : auxDef_7451
  aux_sym_6805 : AuxNs6801
  aux_sym_5007 : auxDef_10419
  aux_sym_4845 : auxDef_8938
  aux_sym_7308 : auxDef_4193
  aux_sym_4531 : auxDef_11298
  size : auxDef_99
  aux_sym_10438 : auxDef_8425
  aux_sym_7149 : auxDef_7232
  aux_sym_6954 : auxDef_2098

theorem aux_lem_33117 (aux_sym_6718 : continuousDef_12) (cells : AuxNs66) (aux_sym_1774 : polyComplexEventuallyDef_2) (aux_sym_6138 : complexAnalyticEventuallyDef_20) (h : AuxNs5867) :
    ringHomComplexDef_32 := by
  have aux_sym_2676 : auxDef_13295 := h.aux_sym_2676
  have aux_sym_5543 : auxDef_13218 := h.aux_sym_5543
  have aux_sym_4659 : ringHomComplexDef_14 := h.aux_sym_4659 aux_sym_5543
  have aux_sym_3697 : ringHomAlgHomDef_73 := h.aux_sym_3697 aux_sym_1774 aux_sym_6138 aux_sym_5543
  have aux_sym_6805 : AuxNs6801 := h.aux_sym_6805
  have aux_sym_5007 : laurentRingHomFinsetDef := h.aux_sym_5007 cells
  have aux_sym_4845 : auxDef_4072 := h.aux_sym_4845 cells aux_sym_5543 aux_sym_6805 aux_sym_5007
  have aux_sym_7308 : ringHomDef_62 := h.aux_sym_7308 cells aux_sym_3697
  have aux_sym_4531 : AuxNs5246 := h.aux_sym_4531 cells aux_sym_7308
  have size : AuxNs32 := h.size aux_sym_4531
  have aux_sym_10438 : ringHomComplexDef_69 := h.aux_sym_10438 cells
  have aux_sym_7149 : ringHomComplexDef_61 := h.aux_sym_7149 cells
  have aux_sym_6954 : ringHomComplexDef_32 := h.aux_sym_6954 aux_sym_6718 cells aux_sym_2676 aux_sym_5543 aux_sym_4659 aux_sym_4845 aux_sym_7308 aux_sym_4531 size aux_sym_10438 aux_sym_7149
  exact aux_sym_6954

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs4853
