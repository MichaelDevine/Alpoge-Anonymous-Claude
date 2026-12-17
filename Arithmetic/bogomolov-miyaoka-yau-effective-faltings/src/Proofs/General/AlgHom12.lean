import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_3455 : auxDef_9732 := by
  intro aux_sym_5944 hM hA hC hR k F _ _ _ _ a ha
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have ha0 : a ≠ 0 := fun h => aux_sym_8036 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply aux_sym_8036 c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := aux_sym_5944 k F a⁻¹ hinv
  rw [P.aux_eq_lem_15486 hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end aux_sym_5167.AuxNs6291
