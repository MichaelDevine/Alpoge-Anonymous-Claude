module
public import Proofs.Computability.Computable30

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

namespace AuxNs932

theorem aux_lem_12409 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (h : AuxNs2565.aux_sym_270 β m G) : AuxNs2565.aux_sym_270 β n G :=
  ⟨h.1, h.2.1.trans hmn, fun α => (h.2.2 α).trans hmn⟩

end AuxNs932

theorem aux_lem_15769 : AuxNs932 := by
  intro d e C e' C' he hC h n σ ν B _ _ _ _ _ _ β ρ hcard hρ F _ _ hd x v hx aux_sym_6395 aux_sym_6589 h_step_25268
  rcases h n σ ν B β ρ hcard hρ F hd x v hx aux_sym_6395 aux_sym_6589 h_step_25268 with ⟨H, aux_sym_8036, hs, hz⟩ | hle
  · exact Or.inl ⟨H, aux_sym_8036, AuxNs932.aux_lem_12409 (he n) hs, hz⟩
  · refine Or.inr (hle.trans (add_le_add le_rfl (add_le_add le_rfl ?_)))
    exact_mod_cast hC n

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
