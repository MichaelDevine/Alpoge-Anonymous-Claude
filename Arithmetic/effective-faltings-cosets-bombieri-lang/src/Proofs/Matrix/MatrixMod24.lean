module
public import Proofs.NumberField.NumberFieldMvpolyMatrix4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

theorem aux_lem_21644 : auxDef_12632 := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end aux_sym_5167.AuxNs1607
