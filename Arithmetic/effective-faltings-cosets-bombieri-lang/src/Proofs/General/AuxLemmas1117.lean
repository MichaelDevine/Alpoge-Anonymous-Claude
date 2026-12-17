module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

namespace AuxNs3019.AuxNs5030

theorem aux_lem_19275 (aux_sym_8200 : mvpolyDef_32) (h_step_44935 : mvpolyDef_294)
    (h_step_16059 : auxDef_7931) (helim : auxDef_5241)
    (h_step_54293 : mvpolyZmodPrimeDef_3) (hprimes : auxDef_10382)
    (hbase : auxDef_4695) (aux_sym_5024 : auxDef_4716) :
    auxDef_1796 := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact aux_sym_5024 (helim aux_sym_8200 h_step_44935 (h_step_16059 aux_sym_8200)) (hprimes h_step_54293) n ih

theorem aux_lem_22257 (h_step_44514 : auxDef_1796) (aux_sym_8200 : mvpolyDef_32)
    (h_step_44935 : mvpolyDef_294) (h_step_18408 : auxDef_1417) (aux_sym_5102 : numberFieldPolyLogDef_8)
    (hdisc : intermediateFieldNumberFieldPolyDef_5) (h_step_54498 : auxDef_2132)
    (h_step_35296 : auxDef_4364) (hmid : polyPrimeEvalDef_5) (h_step_8435 : finsetDef_18)
    (h_step_55511 : numberFieldPolyPrimeDef_3) (h_step_25307 : numberFieldPolyPrimeDef) (h_step_14008 : auxDef_11874)
    (hsep : auxDef_11954) (hbase : auxDef_3236) (aux_sym_5024 : auxDef_1395) :
    auxDef_1870 := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact aux_sym_5024 C h_step_44514
      (h_step_35296 C hmid h_step_8435 (h_step_54498 C h_step_55511 h_step_25307 (h_step_18408 C hC) aux_sym_5102 hdisc))
      (h_step_14008 h_step_44935) (hsep aux_sym_8200) n ih

theorem aux_lem_4845 (aux_sym_8200 : mvpolyDef_32) (h_step_44935 : mvpolyDef_294)
    (h_step_16059 : auxDef_7931) (helim : auxDef_5241)
    (h_step_54293 : mvpolyZmodPrimeDef_3) (hprimes : auxDef_10382)
    (hbase : auxDef_4695) (aux_sym_5024 : auxDef_4716)
    (h_step_18408 : auxDef_1417) (aux_sym_5102 : numberFieldPolyLogDef_8)
    (hdisc : intermediateFieldNumberFieldPolyDef_5) (h_step_54498 : auxDef_2132)
    (h_step_35296 : auxDef_4364) (hmid : polyPrimeEvalDef_5) (h_step_8435 : finsetDef_18)
    (h_step_55511 : numberFieldPolyPrimeDef_3) (h_step_25307 : numberFieldPolyPrimeDef) (h_step_14008 : auxDef_11874)
    (hsep : auxDef_11954) (h_step_47338 : auxDef_3236)
    (h_step_4727 : auxDef_1395) (h_step_51422 : mvpolyDef_201)
    (hres : mvpolyPrimeEvalDef_5) (hper : auxDef_13074) (htop : auxDef_4432) :
    auxDef_1779 :=
  htop hres hper h_step_51422
    (aux_lem_22257
      (aux_lem_19275 aux_sym_8200 h_step_44935 h_step_16059 helim h_step_54293 hprimes hbase aux_sym_5024)
      aux_sym_8200 h_step_44935 h_step_18408 aux_sym_5102 hdisc h_step_54498 h_step_35296 hmid h_step_8435 h_step_55511 h_step_25307 h_step_14008 hsep
      h_step_47338 h_step_4727)

end AuxNs3019.AuxNs5030
