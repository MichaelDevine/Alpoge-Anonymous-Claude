module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs4518

theorem aux_sym_4577 : auxDef_4829 := by
  intro h_step_26655 h_step_39171 f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := h_step_39171 f (h_step_26655 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end aux_sym_5167.AuxNs288.AuxNs4518
