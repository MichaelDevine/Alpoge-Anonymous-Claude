module
public import Proofs.General.AuxLemmas1448
public import Proofs.General.AuxLemmas1414
public import Proofs.General.AuxLemmas1403

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem aux_lem_31019 : AuxNs1361.galoisNumberFieldDef := fun L _ _ _ δ aux_sym_6035 hδ =>
  aux_lem_32812 (aux_lem_678 L) aux_sym_6035 hδ.le
    (Field.AuxNs305.lt_of_galois_number_field_lem L (Field.AuxNs305.of_galois_number_field_lem_26 Field.AuxNs305.aux_lem_9064 L) δ aux_sym_6035 hδ)

theorem aux_lem_11577 : complexDef_65 :=
  AuxNs1361.aux_lem_28611 aux_lem_31019 aux_lem_324

theorem aux_lem_21945 : complexDef_12 :=
  AuxNs1361.aux_lem_2669 aux_lem_31019 aux_lem_324

end aux_sym_9833
