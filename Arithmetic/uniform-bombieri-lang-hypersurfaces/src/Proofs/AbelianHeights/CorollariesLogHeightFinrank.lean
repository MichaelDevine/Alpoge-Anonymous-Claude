module
public import Proofs.WittSubspace.CorollariesInfPlaceNorm
public import Proofs.WittSubspace.CorollariesAbelianHeightsEqPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem log_height_finrank_ne_zero_lem_8 {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, inf_place_prop_of_norm_sum_lem_2,
    prime_spectrum_fin_place_finite_of_sum_lem_2]
  simp only [fin_place_ideal_norm_eq_of_prime_spectrum_lem_28]

end Corollaries
