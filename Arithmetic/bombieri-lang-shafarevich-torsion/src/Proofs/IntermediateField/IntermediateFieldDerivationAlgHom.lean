module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation24

@[expose] public section

namespace AuxNs3019.AuxNs1621

theorem aux_lem_3404 : intermediateFieldDerivationDef_5 := by
  intro K _ _ D s hs z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap q => exact D.map_algebraMap q
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

end AuxNs3019.AuxNs1621
