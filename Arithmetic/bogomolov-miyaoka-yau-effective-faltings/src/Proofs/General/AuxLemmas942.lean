import Proofs.Valuation.ValuationFinrankSubmodule4

namespace aux_sym_5167.AuxNs6291.Height

open AuxNs253

theorem aux_lem_324 (t1 : auxDef_12770) (t2 : auxDef_9098) (aux_sym_9222 : auxDef_2246) (aux_sym_8421 : auxDef_3668) (h1 : auxDef_9621) (h2 : auxDef_517)
    (h3 : auxDef_6912) (h4 : auxDef_4508) (h5 : auxDef_10200) (aux_sym_10106 : auxDef_10146) (h7 : auxDef_13314) (h_step_21241 : AuxNs4864)
    (h_step_256 : auxDef_3885) (h_step_42554 : auxDef_7706) (h_step_11541 : auxDef_4791) (h12 : auxDef_10773) (h13 : auxDef_8544) (h_step_24143 : auxDef_13881)
    (h_step_8262 : auxDef_10410) (h_step_17156 : AuxNs4169) (c : AuxNs2638) (a : ValuationNormNnrealStruct) (m : AuxNs5595) (f : AuxNs5246)
    (b : submoduleLinIndepDef_2) (s : auxDef_483) (u : auxDef_13941) : AuxNs80 :=
  have co := t1 c
  have ex := aux_sym_10106 c a s b co (h1 c m f co (t2 c) (aux_sym_9222 c co (t2 c))) (h3 c m f co (aux_sym_8421 c a m f) (h2 c m)) (h4 a)
  have fl := h_step_42554 c a b (h5 a) ex (h_step_21241 c a b co (h4 a))
  have aux_sym_2417 := h_step_11541 c a b (h5 a)
  have up := h12 u fl aux_sym_2417
  have sg := h_step_24143 (h_step_256 c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  h_step_17156 a u up sg (h_step_8262 a b (h5 a) fl aux_sym_2417 (h13 c a b u) sg)

end aux_sym_5167.AuxNs6291.Height
