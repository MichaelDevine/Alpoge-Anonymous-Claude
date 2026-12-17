import Proofs.LaurentSeries.LaurentRingHomComplex

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
open AuxNs3968.AuxNs4853

structure aux_decl_610 : Prop where
  aux_sym_6718 : continuousDef_12
  cells : AuxNs3968.AuxNs204.AuxNs66
  aux_sym_2087 : aux_decl_999
  aux_sym_3707 : localRingAlgHomDef
  aux_sym_2676 : auxDef_13295
  aux_sym_5543 : auxDef_13218
  aux_sym_4659 : ringHomComplexDef_14
  aux_sym_6805 : AuxNs6801
  aux_sym_5007 : laurentRingHomFinsetDef
  aux_sym_7308 : ringHomDef_62

def auxDef_6396 : Prop := aux_decl_610 → ringHomComplexDef_11

def auxDef_8445 : Prop := aux_decl_610 → ringHomDef_16

def auxDef_11509 : Prop := aux_decl_610 → ringHomDef_16 → auxDef_11696

def auxDef_3759 : Prop := aux_decl_610 → auxDef_11696 → auxDef_6675

def auxDef_6387 : Prop := aux_decl_610 → ringHomComplexDef_20

def auxDef_8320 : Prop := aux_decl_610 → ringHomComplexDef_27

def auxDef_2098 : Prop := aux_decl_610 → ringHomComplexDef_11 → ringHomDef_16 → auxDef_11696 → auxDef_6675 → ringHomComplexDef_20 →
    ringHomComplexDef_27 → ringHomComplexDef_32

structure AuxNs5867 : Prop where
  aux_sym_2178 : auxDef_6396
  aux_sym_2062 : auxDef_8445
  aux_sym_3066 : auxDef_11509
  aux_sym_4643 : auxDef_3759
  aux_sym_10998 : auxDef_6387
  aux_sym_5235 : auxDef_8320
  aux_sym_6954 : auxDef_2098

theorem AuxNs5867.top (h : AuxNs5867) (aux_sym_7778 : aux_decl_610) : ringHomComplexDef_32 := by
  have aux_sym_2178 : ringHomComplexDef_11 := h.aux_sym_2178 aux_sym_7778
  have aux_sym_2062 : ringHomDef_16 := h.aux_sym_2062 aux_sym_7778
  have aux_sym_3066 : auxDef_11696 := h.aux_sym_3066 aux_sym_7778 aux_sym_2062
  have aux_sym_4643 : auxDef_6675 := h.aux_sym_4643 aux_sym_7778 aux_sym_3066
  have aux_sym_10998 : ringHomComplexDef_20 := h.aux_sym_10998 aux_sym_7778
  have aux_sym_5235 : ringHomComplexDef_27 := h.aux_sym_5235 aux_sym_7778
  have aux_sym_6954 : ringHomComplexDef_32 := h.aux_sym_6954 aux_sym_7778 aux_sym_2178 aux_sym_2062 aux_sym_3066 aux_sym_4643
    aux_sym_10998 aux_sym_5235
  exact aux_sym_6954

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs1907
