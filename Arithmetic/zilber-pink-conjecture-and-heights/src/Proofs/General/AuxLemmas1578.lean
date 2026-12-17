import Proofs.General.AuxDefs71

theorem AuxNs3604.aux_lem_11955 (h : GaloisNumberFieldNs65.AuxNs4553) (S : aux_sym_6671.aux_sym_10109) : aux_sym_6671.auxDef_37 S := AuxNs3604.aux_lem_22618 ⟨h.aux_sym_8275, h.ch⟩ S
theorem AuxNs3604.aux_sym_6827 (h : GaloisNumberFieldNs65.AuxNs4553) : ∃ S, aux_sym_6671.auxDef_37 S :=
  Nonempty.elim (AuxNs3604.aux_lem_9421 ⟨h.aux_sym_8275, h.ch⟩) fun S => ⟨S, AuxNs3604.aux_lem_11955 h S⟩
