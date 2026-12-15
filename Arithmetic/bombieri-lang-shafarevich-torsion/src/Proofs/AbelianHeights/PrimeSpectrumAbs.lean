module

public import Proofs.AbelianHeights.MvpolyPoly1234

public section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem prime_spectrum_val_abs_ne_lem_6 {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem abelian_heights_eq_zero_of_prime_spectrum_val_lem {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    normalizedLogAbs w w c = 0 := by
  simp [normalizedLogAbs, placeOrder, h]

theorem abelian_heights_eq_lem_3066 : SuppStruct4 (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ h_eq_hyp_4600
  refine ((prime_spectrum_val_abs_ne_lem_6 hc).union (Filter.eventually_cofinite.1 h_eq_hyp_4600)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [abelian_heights_eq_zero_of_prime_spectrum_val_lem h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end Arithmetic2.AbelianHeights
