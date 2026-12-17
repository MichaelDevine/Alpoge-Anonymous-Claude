module
public import Proofs.NumberField.NumberFieldPlaceRingHomEq
public import Proofs.NumberField.NumberFieldPlaceValuationEq6

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem finrank_lem_9 {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(aux_sym_7900 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, place_ring_hom_eq_of_number_field_lem_6,
    place_sum_eq_lem_2]
  simp only [place_ideal_lem_12]

end AuxNs3019
