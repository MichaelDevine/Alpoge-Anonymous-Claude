module
public import Proofs.NumberField.NumberFieldKaehlerMvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_5114 : auxDef_9290 := by
  intro aux_sym_8036 g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (auxDef_13540 hM ρ c)) ⟨aux_sym_5276 hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : auxDef_13540 hM ρ b ≠ 0 := aux_sym_8036 g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (auxDef_13540 hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end aux_sym_5167.aux_sym_6953
