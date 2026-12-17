module
public import Proofs.Derivation.DerivationMvpolyMatrix24

namespace aux_sym_5167.V.AuxNs1303

public theorem aux_lem_10902 : auxDef_10082 := by
  intro hS aux_sym_5944 hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12
  have hs : 𝒢.derivationLinIndepCardDef_2 a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12⟩
  obtain ⟨N, τ, hb, hu, hl, h_step_32556⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := aux_sym_5944 F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_step_32556 w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_step_32556 w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end aux_sym_5167.V.AuxNs1303
