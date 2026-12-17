import Proofs.NumberField.NumberFieldPlaceMvpoly46

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs108
open aux_sym_5167.One (matrixDef_112)

theorem aux_lem_19204 (hq : AuxNs2603) (hf : AuxNs5225)
    (hm : AuxNs984) (hc : AuxNs5585) (hs : auxDef_7511) (hp : auxDef_1146) :
    AuxNs6737 := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_step_24382 h_step_33947 hKW
    hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hx aux_sym_4750
  have hx0 := h_step_31185.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_step_28594 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, aux_sym_6518, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_step_28594 h_step_53399 aux_sym_5952) hx
  have hΦ := hf F _ K D W x J u aux_sym_6518 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_step_31185.dual hΦ aux_sym_4750
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u aux_sym_6518 κ₁ S ν L hk hs0 hK h_step_24382
    h_step_33947 hKW hθ hT h_step_53399 hL h_step_31185 aux_sym_5952 hx aux_sym_4750 (hq F s r g 𝓛 c x V A hL (by omega) h_step_31185) hk' hν hL'

end aux_sym_5167.AuxNs1036
