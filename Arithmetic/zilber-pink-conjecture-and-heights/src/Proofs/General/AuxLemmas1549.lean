import Proofs.Complex.ComplexMod17
import Proofs.NumberField.NumberFieldMvpolyMatrix128
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation43

set_option autoImplicit false
namespace AuxNs5875.R
open aux_sym_6671 aux_sym_4729 aux_sym_4729.AuxNs4961
theorem aux_lem_30969 (aux_sym_1814 : ∀ (S : aux_sym_10109) D, H.auxDef_2716 (S.C D)) (aux_sym_9883 : aux_sym_4729.H.auxDef_6526) (aux_sym_6549 : auxDef_4405) {F : ℕ → ℕ} (g : AuxStruct114 F) {S : aux_sym_10109}
    (h : ∀ D R, aux_sym_2788 D R → aux_sym_4729.H.AuxStruct101 S D (F R)) : auxDef_4151 (aux_sym_8270 F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have aux_sym_8675 := i.aux_sym_9322.aux_sym_7269
  have u : F R ≤ A 20 (F R) := aux_sym_151 le_rfl
  obtain ⟨ζ, al, z, e, m, b, aux_sym_10448⟩ := aux_sym_9883 D _ _ aux_sym_8675 i.r i.cl i.aux_sym_10448
  obtain ⟨c, l, w⟩ := aux_decl_311 (i := 380) (aux_sym_6549 S D ζ _ m ⟨i.aux_sym_9322.up u, z, ⟨aux_sym_7269 aux_sym_8675, i.r.trans u, al, aux_sym_4729.H.aux_lem_25990 i.cl u⟩, aux_sym_7933 i.aux_sym_2765, aux_sym_7933 i.aux_sym_6827, e⟩
    (aux_sym_1814 S D) (b.trans u) (aux_sym_7933 aux_sym_10448))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (aux_le_lem_6760 g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.aux_lem_9130 · this) (AuxNs1671.R.C.aux_lem_11278 · (fun _ => id) (add_le_add le_rfl this))
end AuxNs5875.R
