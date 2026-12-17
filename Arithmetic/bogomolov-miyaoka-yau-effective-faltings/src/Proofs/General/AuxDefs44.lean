import Proofs.Topology.FilterCardList

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
open Order AuxNs102

structure aux_sym_8238 : Prop where
  normalForm : AuxNs40
  branch : AuxNs364
  aux_sym_10608 : finsetDef_7
  aux_sym_9706 : auxDef_6424
  aux_sym_1356 : auxDef_9091
  aux_sym_4349 : auxDef_13358
  aux_sym_7177 : cardDef_3
  aux_sym_10428 : auxDef_1842
  aux_sym_9046 : auxDef_5619
  chain : AuxNs423
  aux_sym_5806 : auxDef_1006
  aux_sym_2182 : finsetCardSumDef_19
  aux_sym_2881 : cardDef_138
  aux_sym_4481 : subgroupDef_40

def auxDef_4123 : Prop := aux_sym_8238 → auxDef_238

def auxDef_13356 : Prop := aux_sym_8238 → auxDef_3966

def auxDef_3081 : Prop := aux_sym_8238 → auxDef_238 → auxDef_3966 → auxDef_1177

def auxDef_13586 : Prop := aux_sym_8238 → auxDef_11031

def auxDef_14017 : Prop := aux_sym_8238 → auxDef_238 → auxDef_6128

def auxDef_6061 : Prop := aux_sym_8238 → auxDef_10174

def auxDef_13847 : Prop := aux_sym_8238 → auxDef_10174 → cardListProdDef

def auxDef_1905 : Prop := aux_sym_8238 → auxDef_11263

def auxDef_10913 : Prop := aux_sym_8238 → cardDef_91

def auxDef_5030 : Prop := aux_sym_8238 → auxDef_10174 → cardDef_91 → auxDef_6835

structure AuxNs5867 : Prop where
  erase : auxDef_4123
  aux_sym_7064 : auxDef_13356
  aux_sym_8153 : auxDef_3081
  aux_sym_9693 : auxDef_13586
  aux_sym_7461 : auxDef_14017
  aux_sym_10770 : auxDef_6061
  aux_sym_6254 : auxDef_13847
  aux_sym_5821 : auxDef_1905
  aux_sym_2218 : auxDef_10913
  aux_sym_10949 : auxDef_5030

structure AuxStruct191 : Prop where
  erase : auxDef_238
  aux_sym_8153 : auxDef_1177
  aux_sym_9693 : auxDef_11031
  aux_sym_7461 : auxDef_6128
  aux_sym_6254 : cardListProdDef
  aux_sym_5821 : auxDef_11263
  aux_sym_10949 : auxDef_6835

theorem AuxNs5867.top (h : AuxNs5867) (aux_sym_4681 : aux_sym_8238) : AuxStruct191 := by
  have erase : auxDef_238 := h.erase aux_sym_4681
  have aux_sym_7064 : auxDef_3966 := h.aux_sym_7064 aux_sym_4681
  have aux_sym_8153 : auxDef_1177 := h.aux_sym_8153 aux_sym_4681 erase aux_sym_7064
  have aux_sym_9693 : auxDef_11031 := h.aux_sym_9693 aux_sym_4681
  have aux_sym_7461 : auxDef_6128 := h.aux_sym_7461 aux_sym_4681 erase
  have aux_sym_10770 : auxDef_10174 := h.aux_sym_10770 aux_sym_4681
  have aux_sym_6254 : cardListProdDef := h.aux_sym_6254 aux_sym_4681 aux_sym_10770
  have aux_sym_5821 : auxDef_11263 := h.aux_sym_5821 aux_sym_4681
  have aux_sym_2218 : cardDef_91 := h.aux_sym_2218 aux_sym_4681
  have aux_sym_10949 : auxDef_6835 := h.aux_sym_10949 aux_sym_4681 aux_sym_10770 aux_sym_2218
  exact ⟨erase, aux_sym_8153, aux_sym_9693, aux_sym_7461, aux_sym_6254, aux_sym_5821, aux_sym_10949⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs3501
