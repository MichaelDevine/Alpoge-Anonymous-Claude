import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldValuationPoly43
set_option autoImplicit false
open AuxNs2186.W Fintype in
theorem AuxNs2186.AuxNs993.V.aux_sym_5460 (pow : aux_sym_9017.auxDef_12860) : AuxNs2186.V.cardDef_30 := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => aux_sym_5701.mono (j := 4) (.pow (.aux_decl_289 .aux_decl_256) (.aux_decl_289 .aux_decl_256)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := AuxNs2186.AuxNs993.V.card_nonempty_of_alg_hom_lem pow h_step_24963 aux_sym_4243.fg tb aux_sym_4243.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, aux_sym_4243.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι aux_sym_9569 => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι aux_sym_9569).1, (b I A L ι aux_sym_9569).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
