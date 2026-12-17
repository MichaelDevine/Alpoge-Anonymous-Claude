import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9861
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs ENNReal
noncomputable section

theorem aux_decl_279 : auxDef_6004 := fun σ _ c h =>
  (σ.aux_decl_431 (fun n i t => ∀ m ≤ n, c m i t) (fun _ _ _ _ l a m b => a m (b.trans l)) h).imp fun _ a n =>
    (a n).mono fun _ b => b n le_rfl

end
end AuxNs5267.aux_sym_9861
