import Proofs.Scheme.SchemeIntermediateFieldDerivationEq2

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126
open AuxNs6399

theorem aux_lem_3236 (h : AuxStruct64) : auxDef_5947 := by
  intro K L _ _ _ _ Φ d S W U hW aux_sym_1303
  obtain ⟨γ, g⟩ := h.fld_2305 K L Φ d S
  obtain ⟨τ, c⟩ := h.fld_1916 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (aux_sym_1303 a).2
  obtain ⟨m, hm, V, s, aux_sym_3895, u, r⟩ := Φ.aux_sym_7363 ⊤ y trivial
  obtain ⟨v, aux_sym_6589⟩ := ex (aux_sym_9398 n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, aux_lem_13841 n u aux_sym_6589, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul aux_sym_6589 (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (aux_ne_zero_lem_300 (aux_sym_8186 _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (aux_lem_40 (n'.2 _ (r z (sp.mem_open V.2 (e aux_sym_1303 ▸ aux_sym_3895))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end aux_sym_5167.AuxNs99.aux_sym_5586
