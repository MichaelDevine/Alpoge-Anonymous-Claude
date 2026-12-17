import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly45
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs5267.aux_sym_7320
open aux_sym_10004 MvPolynomial Module IntermediateField Filter aux_sym_10583 AuxNs ENNReal
noncomputable section

def auxDef_10372 (σ : AuxStruct286) : AuxNs6818.aux_sym_6058.AuxStruct297 where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.aux_eq_lem_283 _).trans (σ.eq_zero_of_ennreal_nnreal_lem ofReal_ne_top)
theorem aux_iff_lem_433 (σ : AuxStruct286) (a : σ.Q) : (auxDef_10372 σ).AuxStruct101 a ↔ aux_sym_9152 a ∧ σ.aux_sym_9676 ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem aux_lem_11271 (σ : AuxStruct286) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ aux_sym_9152 a ∧ σ.aux_sym_9676 ![1, a] ≠ ⊤ :=
  (auxDef_10372 σ).subfield_iff_lem.imp fun _ h a => (h a).trans (aux_iff_lem_433 σ a)
theorem aux_lem_16675 (σ : AuxStruct286) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, aux_sym_9152 (a i) ∧ σ.aux_sym_9676 ![1, a i] ≠ ⊤) : σ.aux_sym_9676 a ≠ ⊤ :=
  (auxDef_10372 σ).aux_lem_16675 a fun i => (aux_iff_lem_433 σ _).2 (h i)

end
end AuxNs5267.aux_sym_7320
