import Proofs.Derivation.DerivationMvpolySubmodule15
namespace aux_sym_5167.aux_sym_7037

theorem aux_sym_10085 : auxDef_7688 := fun aux_sym_7773 hD hT h_step_28935 h_step_10328 h_step_49761 aux_sym_9300 hK =>
  { toAlgHomComplexStruct := hK
    fld_779 := fun hC => AuxNs1324.complex_le_lem_34 h_step_49761 hC
    zero := fun hC => AuxNs1324.aux_lem_19200 hT hK hC
    one := fun hC => AuxNs1324.aux_sym_5332 hT hK hC
    nat := fun hC aux_sym_5630 => AuxNs1324.aux_lem_21201 hT hK hC aux_sym_5630
    sub := fun hC hφ hψ => AuxNs1324.aux_lem_9411 hT hK hC hφ hψ
    div := fun hC hφ hψ => AuxNs1324.aux_lem_6604 hT hK hC hφ hψ
    smul := fun hC ha hφ => AuxNs1324.of_complex_lem_938 hT hK hC ha hφ
    pow := fun hC hφ aux_sym_5630 => AuxNs1324.aux_lem_2773 hD hT hK h_step_28935 hC hφ aux_sym_5630
    zpow := fun hC hφ aux_sym_5630 => AuxNs1324.aux_lem_8220 hD hT hK h_step_28935 hC hφ aux_sym_5630
    sum := fun hC aux_sym_5952 hφ => AuxNs1324.sum_lem_26 hD hT hK h_step_28935 hC aux_sym_5952 hφ
    prod := fun hC aux_sym_5952 hφ => AuxNs1324.prod_lem_55 hD hT hK h_step_28935 hC aux_sym_5952 hφ
    aux_sym_5331 := fun hC aux_sym_8498 hφ hψ hy => AuxNs1324.aeval_of_complex_lem hD hT hK h_step_28935 hC aux_sym_8498 hφ hψ hy
    fld_628 := fun e hC aux_sym_7413 hb h => AuxNs1324.exists_of_complex_lem_23 hK e hC aux_sym_7413 hb h
    fld_2540 := fun e hC aux_sym_7413 hb h => AuxNs1324.of_complex_lem_273 hD hK e hC aux_sym_7413 hb h
    aux_sym_1508 := fun hC hX hφ => AuxNs1324.of_complex_lem_641 hD hT hK h_step_28935 h_step_10328 h_step_49761 aux_sym_9300 hC hX hφ
    complex_fld_15 := fun e hC aux_sym_7413 hb h => AuxNs1324.exists_of_complex_lem_12 hD hK aux_sym_7773 h_step_10328 e hC aux_sym_7413 hb h
    indep := fun hC aux_sym_5952 hφ => AuxNs1324.lin_indep_complex_lem_12 hD hT hK h_step_28935 hC aux_sym_5952 hφ
    span := fun hC aux_sym_5952 hφ hψ => AuxNs1324.submodule_complex_mem_lem hD hT hK h_step_28935 hC aux_sym_5952 hφ hψ }

end aux_sym_5167.aux_sym_7037

