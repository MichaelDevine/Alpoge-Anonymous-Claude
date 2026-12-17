import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs7
import Proofs.Derivation.DerivationMatrixDetEqZero
set_option autoImplicit false

namespace AuxNs5267.aux_sym_2504

theorem aux_sym_7737 : auxDef_7244 := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC aux_sym_5952
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * aux_sym_211 D h) / aux_sym_211 D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * aux_sym_211 D h) / aux_sym_211 D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff aux_sym_5952]
    exact DerivationMatrixNs.matrix_det_eq_lem_28 hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨DerivationMatrixNs.aux_lem_28218 hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ aux_sym_5952]⟩

end AuxNs5267.aux_sym_2504
