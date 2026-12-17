module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank2

@[expose] public section

namespace AuxNs3019

theorem aux_lem_21564 : auxDef_5191 := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ aux_sym_2099 => le_trans ?_ (hC W hΔ aux_sym_2099)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end AuxNs3019
