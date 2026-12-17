module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField15

@[expose] public section

namespace AuxNs3019

theorem aux_lem_17100 (hr : weierstrassNumberFieldAlgHomDef_10) (ho : weierstrassNumberFieldAlgHomDef_4) (he : weierstrassNumberFieldRingHomDef_4)
    (hc : numberFieldRingHomPrimeDef_4) : weierstrassNumberFieldPrimeDef_14 := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem aux_lem_14158 (ho : weierstrassGaloisIntermediateFieldDef_10) (hc : auxDef_2773) : weierstrassGaloisIntermediateFieldDef_4 := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end AuxNs3019
