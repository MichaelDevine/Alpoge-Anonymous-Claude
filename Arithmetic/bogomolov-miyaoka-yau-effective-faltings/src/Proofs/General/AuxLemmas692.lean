import Proofs.General.AuxLemmas804

namespace aux_sym_5167.AuxNs6225.AuxNs9

theorem aux_lem_324 (h1 : AuxNs5302) (h2 : AuxNs6327) (h3 : auxDef_4358) (h4 : auxDef_6516) (h5 : auxDef_7596) (p : AuxNs1230)
    (m : AuxStruct317) (f : aux_decl_748) (c : Core) (d : auxDef_10453) :
    (AuxNs326 → numberFieldDef_202) ∧ (numberFieldMvpolyDef_16 → numberFieldPlaceMatrixDef_39) :=
  have aux_sym_1403 := h3 (h2 p m.split (h1 d)) m.aux_sym_597 m.coords
  ⟨h4 p aux_sym_1403 f c, h5 p aux_sym_1403 f c⟩

end aux_sym_5167.AuxNs6225.AuxNs9
