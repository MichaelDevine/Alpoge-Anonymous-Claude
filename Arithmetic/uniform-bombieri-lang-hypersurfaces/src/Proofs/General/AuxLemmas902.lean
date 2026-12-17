module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_sym_229 : AuxNs1830 := by
  intro aux_sym_9085 transfer sections h_step_52901 regular aux_sym_9178 aux_sym_4057 lang h_step_26892 count aux_sym_6235
  refine ⟨fun ⟨h₀, hc, aux_sym_6476⟩ => ?_, fun ⟨h₀, hc, aux_sym_6476⟩ => ?_⟩
  · have aux_sym_4070 := aux_lem_2562 aux_sym_6476
    have ce := h₀.aux_lem_28837 0 fun _ h => aux_sym_9085 _ _ h
    have aux_sym_3879 := h₀.aux_lem_28837 0 fun _ h =>
      transfer _ _ h (aux_sym_4070.at h₀ 0).aux_sym_5867.1 (aux_sym_4070.at h₀ 0).aux_sym_5867.2.2.2.2.2.2.1
    have aux_sym_3597 := h₀.aux_lem_28837 1 fun _ h =>
      aux_sym_9178 _ _ h (aux_sym_4070.at h₀ 1).aux_sym_5867.1 (ce.at h₀ 1) (aux_sym_3879.at h₀ 1)
    have aux_sym_2231 := h₀.aux_lem_28837 2 fun _ h =>
      (aux_sym_4057 _ _ h (aux_sym_4070.at h₀ 2).aux_sym_5867.1 (aux_sym_4070.at h₀ 2).aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_3597.at h₀ 2)).1
        (aux_sym_4070.at h₀ 2).aux_sym_8142
    have hs := h₀.aux_lem_28837 0 fun _ h => sections _ _ h (aux_sym_4070.at h₀ 0).aux_sym_5867.1
      (aux_sym_4070.at h₀ 0).aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_4070.at h₀ 0).aux_sym_7000
    have la := h₀.aux_lem_28837 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (aux_sym_2231.at h₀ 3)
    have aux_sym_3452 := h₀.aux_lem_28837 4 fun _ h => h_step_26892 regular _ _ h (la.at h₀ 4)
    have pc := h₀.aux_lem_28837 0 fun _ h => count _ _ h
    have lc := h₀.aux_lem_28837 5 fun _ h =>
      aux_sym_6235 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (aux_sym_3452.at h₀ 5)
    have top : ∀ b, (aux_sym_1727 auxDef_13708)^[99 ^ 0] b ≤ auxDef_9936 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_step_52901 _ hc, (aux_sym_2231.next h₀) _ top, (la.next h₀) _ top, (aux_sym_3452.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have aux_sym_4070 := aux_lem_2562 aux_sym_6476
    have aux_sym_3597 := h₀.aux_lem_28837 0 fun _ h =>
      aux_sym_9178 _ _ h (aux_sym_4070.at h₀ 0).weak.aux_sym_5867.1 (aux_sym_4070.at h₀ 0).aux_sym_9085 (aux_sym_4070.at h₀ 0).transfer
    have aux_sym_2231 := h₀.aux_lem_28837 1 fun _ h => (aux_sym_4057 _ _ h (aux_sym_4070.at h₀ 1).weak.aux_sym_5867.1
      (aux_sym_4070.at h₀ 1).weak.aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_3597.at h₀ 1)).2 (aux_sym_4070.at h₀ 1).aux_sym_8142
    have hs := h₀.aux_lem_28837 0 fun _ h => sections _ _ h (aux_sym_4070.at h₀ 0).weak.aux_sym_5867.1
      (aux_sym_4070.at h₀ 0).weak.aux_sym_5867.2.2.2.2.2.2.2.1 (aux_sym_4070.at h₀ 0).weak.aux_sym_7000
    have la := h₀.aux_lem_28837 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (aux_sym_2231.at h₀ 2)
    have top : ∀ b, (aux_sym_1727 auxDef_12757)^[99 ^ 0] b ≤ auxDef_1633 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_step_52901 _ hc, (aux_sym_2231.next h₀) _ top, (la.next h₀) _ top⟩

end aux_sym_5167.AuxNs890
