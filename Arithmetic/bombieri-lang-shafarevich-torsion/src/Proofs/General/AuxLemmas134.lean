import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.IntermediateField.IntermediateFieldValuationAlgHomEq

set_option autoImplicit false
namespace aux_sym_4033

theorem aux_lem_21778 : AuxNs836 := fun k E J _ _ _ _ _ _ p A _ τ κ _ a b hA h => by
  obtain ⟨q, z, M, X, h1, h2, h3, h4, h5, aux_sym_10106⟩ := AuxNs1047.aux_decl_21 k E J (Fin (p + 1)) A (aux_sym_62 τ) κ a b hA h
  have ne : ∀ i, (X i : E) ≠ 0 := fun i => by simpa using h1 i
  exact ⟨q, z, ⟨M, fun i => (X i : E) / X 0, div_self (ne 0), fun i => div_ne_zero (ne i) (ne 0), h2⟩, X, h3, h4, fun _ => rfl, fun W _ => h5 W, aux_sym_10106⟩

end aux_sym_4033
