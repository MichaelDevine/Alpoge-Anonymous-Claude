import Proofs.NumberField.NumberFieldMatrixLog5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_19185 : AuxNs4526 → matrixDef_99 := by
  intro congr A ι κ _ _ t t' S h
  have h_step_13495 : A.B.aux_sym_358 t S = A.B.aux_sym_358 t' S := by
    unfold AuxNs4244.aux_sym_358
    exact tsum_congr fun ℓ => by rw [congr A ℓ t t' S h]
  unfold aux_sym_219
  rw [AuxNs5324.aux_eq_lem_6030 h, AuxNs5324.aux_eq_lem_31 h, h_step_13495]

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.aux_sym_116
