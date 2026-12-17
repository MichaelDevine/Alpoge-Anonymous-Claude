module
public import Proofs.General.AuxLemmas1095
public import Proofs.General.AuxLemmas1174
public import Proofs.General.AuxLemmas1159
public import Proofs.General.AuxLemmas1205

@[expose] public section

namespace aux_sym_5167.V

theorem AuxNs207.mono {𝒟 h_step_43268 : Set ℕ} (h : AuxNs207 𝒟) (sub : h_step_43268 ⊆ 𝒟) : AuxNs207 h_step_43268 := fun X hs B _ ξ h₀ h₁ =>
  let ⟨S, G, hS, hG, hT, H⟩ := h X hs B ξ h₀ h₁
  ⟨S, G, hS, hG, hT, fun δ hδ C => let ⟨e, he⟩ := H δ hδ C; ⟨e, fun d hd => he d (sub hd)⟩⟩

namespace aux_sym_6479

theorem aux_lem_3828 (gate : AuxNs207 {1}) : finsetDef_74 :=
  aux_sym_66.aux_lem_3828 AuxNs5464.aux_lem_14391
    (AuxNs3730.aux_lem_2833 aux_sym_66.aux_sym_2113.2.2 (AuxNs370.aux_lem_12.2.2 AuxNs5957.aux_sym_1777 gate))

theorem aux_lem_2788 (gate : AuxNs207 {1}) : aux_sym_4157.auxDef_11775 := aux_sym_340.aux_lem_14547 (aux_lem_3828 gate)

end aux_sym_6479
end aux_sym_5167.V
