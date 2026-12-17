module

public import Proofs.NumberField.NumberFieldKaehlerMvpoly

public section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem aux_ne_lem_177 {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem eq_zero_of_number_field_lem {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    normalizedLogAbs_2 w w c = 0 := by
  simp [normalizedLogAbs_2, aux_sym_3788, h]

theorem aux_lem_31474 : auxDef_4365 (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ h_step_26664
  refine ((aux_ne_lem_177 hc).union (Filter.eventually_cofinite.1 h_step_26664)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [eq_zero_of_number_field_lem h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end aux_sym_5167.aux_sym_6953
