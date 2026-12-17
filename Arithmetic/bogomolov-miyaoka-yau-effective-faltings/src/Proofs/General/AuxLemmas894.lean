import Proofs.IntermediateField.IntermediateFieldValuationDerivation37

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291

theorem aux_lem_324 (h1 : auxDef_6756) (h2 : auxDef_1312) (h3 : auxDef_11468) (h4 : auxDef_10123) (h5 : auxDef_8763) (aux_sym_10106 : auxDef_14227)
    (h7 : auxDef_7567) (h_step_21241 : auxDef_13066) (h_step_256 : auxDef_4859) (h_step_42554 : auxDef_2560) (h_step_11541 : auxDef_7715)
    (h12 : auxDef_4114) (h13 : auxDef_8366) (h_step_24143 : auxDef_10048) (h_step_8262 : auxDef_3064) (h_step_17156 : auxDef_13661)
    (h_step_16774 : auxDef_13060) (h_step_36220 : auxDef_9304) (h_step_9170 : auxDef_8032) (h_step_41701 : auxDef_12969) (h21 : auxDef_6258)
    (h_step_11716 : auxDef_3337) (h23 : auxDef_317) (h_step_43846 : auxDef_1051) (h_step_24191 : auxDef_13938) (h_step_27729 : auxDef_6858) (h_step_19903 : auxDef_5410)
    (h_step_45654 : auxDef_10448) (h_step_47760 : auxDef_10078) (h_step_38790 : auxDef_12630) (h31 : auxDef_13316) :
    AuxNs2638 → auxDef_126 → AuxNs6813.valuationAlgHomNnrealDef_20 → AuxNs6813.algHomDef_105 → AuxNs263 := fun c p e d =>
  have aux_sym_8556 : valuationNnrealDef_8 := h1
  have aux_sym_5036 : valuationNnrealDef_22 := h2
  have h_step_28724 : valuationAlgHomNnrealDef_24 := h3 e aux_sym_5036
  have aux_sym_9095 : valuationTraceAlgHomDef := h4 e
  have aux_sym_962 : sumDef_3 := h5
  have aux_sym_470 : auxDef_14089 := aux_sym_10106 aux_sym_962
  have aux_sym_8915 : polyDef_199 := h7 c
  have aux_sym_3699 : AuxNs6470 := h_step_21241 c d
  have aux_sym_8986 : algHomEvalSumDef_4 := h_step_256 c aux_sym_3699 aux_sym_8915
  have aux_sym_1537 : polyDef_195 := h_step_42554 c aux_sym_3699 aux_sym_8915
  have aux_sym_6901 : algHomSumDef := h_step_11541 c aux_sym_3699
  have traceForm : AuxNs180 := h12 c aux_sym_3699 aux_sym_8915 aux_sym_8986 aux_sym_6901
  have h_step_20608 : derivationSumDef_3 := h13 c aux_sym_3699
  have aux_sym_5589 : derivationLinearMapDef_4 := h_step_24143 c p aux_sym_3699 traceForm h_step_20608
  have aux_sym_5556 : AuxNs5223 := h_step_8262 aux_sym_3699 aux_sym_1537
  have aux_sym_1900 : valuationNnrealDef_26 := h_step_17156 aux_sym_5036 h_step_28724 aux_sym_9095 aux_sym_3699 aux_sym_1537
  have below : AuxNs1162 := h_step_16774 aux_sym_5036 aux_sym_470 aux_sym_3699 aux_sym_1537
  have aux_sym_7165 : valuationPolyAlgHomDef_5 := h_step_36220 aux_sym_5036
  have aux_sym_9682 : valuationAlgHomNnrealDef_8 := h_step_9170 aux_sym_5036 aux_sym_470 aux_sym_3699 aux_sym_1537 aux_sym_7165
  have aux_sym_2801 : valuationPolyNnrealDef := h_step_41701 aux_sym_5036
  have aux_sym_426 : AuxNs3282 := h21 aux_sym_5036
  have aux_sym_1004 : valuationDerivationPolyDef := h_step_11716 aux_sym_2801 aux_sym_426
  have aux_sym_939 : AuxNs5212 := h23 c e aux_sym_5036 aux_sym_3699 aux_sym_1004
  have h_step_11779 : valuationNnrealSumDef_5 := h_step_43846 aux_sym_5036
  have h_step_49282 : valuationNnrealSumDef := h_step_24191 aux_sym_5036 aux_sym_3699 aux_sym_6901 traceForm h_step_11779
  have parent : valuationNnrealSumDef_4 := h_step_27729
  have edge : AuxNs419 := h_step_19903 parent
  have aux_sym_2940 : valuationNnrealSumDef_3 := h_step_45654 aux_sym_6901 traceForm aux_sym_5556 h_step_49282 parent
  have aux_sym_1841 : valuationNnrealDef_19 := h_step_47760 aux_sym_6901 traceForm h_step_49282 edge
  have h_step_4166 : matrixDetExpDef := h_step_38790
  have aux_sym_6239 : valuationNnrealDef_21 := h31 h_step_4166
  ⟨aux_sym_8556, aux_sym_5036, h_step_28724, aux_sym_962, aux_sym_9095, aux_sym_470, aux_sym_8915, aux_sym_8986, aux_sym_3699, aux_sym_1537, aux_sym_6901, traceForm, aux_sym_5589,
    aux_sym_5556, aux_sym_1900, below, aux_sym_9682, aux_sym_939, aux_sym_2940, aux_sym_1841, h_step_4166, aux_sym_6239⟩

end aux_sym_5167.AuxNs6225.Val
