import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_7751 : auxDef_11005 := by
  intro hO k F _ _ _ _ Φ Ψ P f
  unfold Frame.aux_sym_81
  congr 1
  have h1 := hO k F Ψ.D Φ.D Ψ.x Ψ.hD
  have h2 := hO k F Φ.D Ψ.D Φ.x Φ.hD
  have ha : Φ.D P.aux_sym_350 = Φ.D Ψ.x * Ψ.D P.aux_sym_350 := by
    conv_lhs => rw [h1]
    rfl
  have hb : Ψ.D Φ.x * Φ.D Ψ.x = 1 := by
    have := Ψ.hD
    conv_lhs at this => rw [h2]
    exact this
  have aux_sym_8036 : Φ.D Ψ.x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hc : Ψ.D Φ.x = (Φ.D Ψ.x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [ha, hc]
  ring

end aux_sym_5167.AuxNs6291
