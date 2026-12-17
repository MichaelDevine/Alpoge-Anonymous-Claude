import Proofs.General.AuxLemmas1470

namespace aux_sym_4729.J
def aux_sym_3205 (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem aux_sym_9378 : aux_sym_2504 7 0 aux_sym_3205 := fun _ _ l R => (aux_le_lem_9940 7 R).trans (l R)
def auxDef_2202 (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem aux_sym_7587 : aux_sym_2504 8 0 auxDef_2202 := fun _ _ l R => (aux_le_lem_9940 8 R).trans (l R)
def aux_sym_3537 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem aux_sym_1301 : aux_sym_2504 9 0 aux_sym_3537 := fun _ _ l R => (aux_le_lem_9940 9 R).trans (l R)
def aux_sym_1689 (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem aux_sym_1847 : aux_sym_2504 10 0 aux_sym_1689 := fun _ _ l R => (aux_le_lem_9940 10 R).trans (l R)
end aux_sym_4729.J
