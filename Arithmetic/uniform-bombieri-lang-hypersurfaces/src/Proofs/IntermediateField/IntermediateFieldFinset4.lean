import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq36

set_option autoImplicit false
namespace AuxNs2186.AuxNs6517.W
open IntermediateField Set

theorem aux_sym_2866 (eta : aux_sym_9017.auxDef_8522) (aux_sym_6750 : AuxNs2186.mvpolyAevalDef_80) : AuxNs2186.W.mvpolyAevalDef_38 := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, aux_sym_8380, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine aux_decl_21 aux_sym_6750 hz.1 hs eta top' T hT aux_sym_8380 fun τ m => ?_
  obtain ⟨φ, aux_sym_5027, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, aux_sym_5027, fun O o => (le_mul_of_one_le_right' (aux_sym_9017.aux_le_lem_338 _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (aux_sym_9017.aux_le_lem_7029 ![τ] O 0)
end AuxNs2186.AuxNs6517.W
