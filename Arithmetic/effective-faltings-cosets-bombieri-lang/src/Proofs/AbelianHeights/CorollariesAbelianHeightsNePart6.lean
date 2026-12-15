module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumEq

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private theorem abelian_heights_ne_zero_lem_156 (F : Type) [Field F] [NumberField F] (hP : PrimeSpectrumIdealNormIdealStruct28) :
    logarithmicRadical (-1 : F) ≤ log 2 := by
  have h_closed_hyp_32 : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F ((-1 : F) - 1) ≠ 1) ↔ ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1 : v.valuation F (-1 : F) = 1 := by simp
    have h2 : v.valuation F ((-1 : F) - 1) = v.valuation F (((2 : ℕ) : 𝓞 F) : F) := by
      rw [show (-1 : F) - 1 = -(((2 : ℕ) : 𝓞 F) : F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2 : ℕ) : 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold logarithmicRadical
  convert h using 2
  refine finsum_congr fun v => ?_
  have := h_closed_hyp_32 v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]

theorem abelian_heights_ne_zero_lem_96 : AbelianHeightsStruct188 := by
  intro F _ _ δ B hδ h_eq_hyp_5358
  have h_step_hyp_11710 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := h_eq_hyp_5358 (-1) h_step_hyp_11710 hne1
  have h_eq_hyp_7622 : ht (-1 : F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := abelian_heights_ne_zero_lem_156 F prime_spectrum_eq_lem_4
  rw [h_eq_hyp_7622] at hh
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have : 0 ≤ logarithmicRadical (-1 : F) + B := nonneg_of_mul_nonneg_right hh hpos
  linarith

end Corollaries
