import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open AuxNs6291

theorem aux_lem_324 (h1 : auxDef_12542) (h2 : auxDef_4578) (h3 : auxDef_6910) (h4 : auxDef_6000) (h5 : auxDef_11719) (aux_sym_10106 : auxDef_8423)
    (h7 : AuxNs4754) (h_step_21241 : AuxNs1395) (h_step_256 : auxDef_7305) (h_step_42554 : auxDef_3069) (h_step_11541 : auxDef_9779) (h12 : auxDef_12884)
    (h13 : auxDef_5824) (h_step_24143 : auxDef_13507) (h_step_8262 : auxDef_1472) (h_step_17156 : auxDef_12262) (h_step_16774 : auxDef_896) (h_step_36220 : auxDef_4339) (h_step_9170 : auxDef_2368)
    (h_step_41701 : auxDef_13808) (h21 : auxDef_5253) (h_step_11716 : auxDef_9135) (h23 : auxDef_3828) (h_step_43846 : auxDef_10773) (h_step_24191 : auxDef_11819) (h_step_27729 : auxDef_9506)
    (h_step_19903 : AuxNs5005) (h_step_45654 : auxDef_3901) (h_step_47760 : auxDef_2660) (h_step_38790 : auxDef_4372) (h31 : auxDef_953) (h32 : auxDef_13418)
    (h_step_32283 : auxDef_2450) (aux_sym_4030 : auxDef_9083) (h_step_18467 : auxDef_544) (h_step_48463 : auxDef_6017) (h_step_7205 : auxDef_2520) (h_step_53984 : auxDef_7596)
    (h_step_41027 : auxDef_5856) :
    AuxStruct41 → auxDef_12150 → Val.AuxNs263 → AuxNs9.AuxNs1230 → aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → aux_sym_141 → AuxNs1184 → AuxNs326 ∧ numberFieldMvpolyDef_16 := fun k n v p t s l f =>
  have h_step_50017 : finsetEvalDef := h1 v.poly
  have h_step_33007 : AuxNs315 := h2 k.aux_sym_5632 v.aux_sym_3699
  have h_step_44243 : valuationNnrealIInfDef_2 := h3 k.aux_sym_5632 v h_step_33007
  have h_step_55790 : valuationNnrealIInfDef := h4 k.aux_sym_5632 v v.aux_sym_8986 h_step_50017 h_step_33007
  have points' : AuxNs395 := h5 k.aux_sym_5632 v.aux_sym_8556 h_step_33007 h_step_44243 h_step_55790
  have h_step_27579 : AuxNs170 := aux_sym_10106 k.aux_sym_5632 v.aux_sym_3699
  have h_step_8907 : AuxNs285 := h7 t.aux_sym_6674 points'
  have h_step_25815 : auxDef_110 := h_step_21241 k.aux_sym_5632 t h_step_33007 points'
  have h_step_30230 : auxDef_3403 := h_step_256 l.1 t points' h_step_25815
  have h_step_26316 : subfieldDef_7 := h_step_42554 t
  have h_step_32552 : subfieldDef_8 := h_step_11541 t h_step_26316
  have aux_sym_8078 : AuxNs332 := h12 t.aux_sym_6674
  have h_step_52460 : derivationAlgHomDef_22 := h13 k.aux_sym_5632
  have volume' : aux_sym_116 := h_step_24143 k.fld_761 l.2.1 t points'
  have h_step_32418 : AuxStruct92 := h_step_8262 k n l.1 l.2.2.1 f h_step_30230 aux_sym_8078 h_step_52460 volume'
  have h_step_30782 : eventuallyDef_10 := h_step_17156 s
  have inner' : AuxNs29 := h_step_16774 t s h_step_32552 aux_sym_8078 h_step_32418 h_step_30782
  have h_step_39679 : finrankLogSumDef := h_step_36220 v.aux_sym_8556 p
  have h_step_16096 : AuxNs404 := h_step_9170 p h_step_39679
  have h_step_42310 : aux_sym_644 := h_step_41701 p h_step_39679
  have h_step_39183 : auxDef_2654 := h21 k.aux_sym_5632 v.aux_sym_3699 t.aux_sym_6674
  have level' : AuxNs345 := h_step_11716 t s h_step_27579 h_step_32552 h_step_39183
  have h_step_51306 : auxDef_11366 := h23 p t.aux_sym_6674 points' h_step_27579 h_step_39679 h_step_42310 h_step_39183 level'
  have upper' : auxDef_5947 := h_step_43846 t.aux_sym_6674 points' h_step_8907 h_step_30230 h_step_39679 h_step_39183
  have h_step_24019 : auxDef_204 := h_step_24191 k.aux_sym_5632 k.fld_2115
  have h_step_22399 : linearMapDef_100 := h_step_27729 k.aux_sym_5632 v.aux_sym_3699 h_step_33007
  have aux_sym_6669 : auxDef_2983 := h_step_19903 k.aux_sym_5632 v v.aux_sym_8986 h_step_33007
  have h_step_53644 : auxDef_61 := h_step_45654 t.aux_sym_6674 h_step_22399 aux_sym_6669
  have first' : AuxNs5869 := h_step_47760 s h_step_24019 h_step_53644
  have down' : AuxNs450 := h_step_38790 s
  have up' : aux_sym_10408 := h31 k.aux_sym_5632 s h_step_53644
  have aux_sym_10606 : aux_sym_309 := h32 s h_step_53644 down'
  have close' : AuxNs5183 := h_step_32283 t s points' h_step_27579 h_step_32552 down'
  have start' : auxDef_10779 := aux_sym_4030 p t s first' down' aux_sym_10606 close'
  have h_step_55442 : AuxNs5669 := h_step_18467 s h_step_27579 h_step_8907
  have h_step_26822 : AuxNs339 := h_step_48463 l.1 s points' h_step_27579 h_step_8907
  have h_step_20945 : AuxNs182 := h_step_7205 p s aux_sym_8078 h_step_30782 inner' h_step_16096 upper' up' h_step_55442 h_step_26822
  have second' : aux_sym_28 := h_step_53984 l.2.2.2 level' start' h_step_20945
  have h_step_15103 : AuxNs326 := h_step_41027 p h_step_51306 second'
  ⟨h_step_15103, second'⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
