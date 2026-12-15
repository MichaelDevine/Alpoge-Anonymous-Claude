import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField IsDedekindDomain

namespace AbelianHeightsNs272

variable {F : Type} [Field F] [NumberField F]

theorem abelian_heights_le_of_prime_spectrum_lem_34 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem abelian_heights_eq_of_prime_spectrum_lem_12 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (abelian_heights_le_of_prime_spectrum_lem_34 v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := abelian_heights_le_of_prime_spectrum_lem_34 v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end AbelianHeightsNs272

open AbelianHeightsNs272 in
theorem abelian_heights_eq_lem_892 : AbelianHeightsNs272 := by
  intro hS F _ _ q G j x y
  have zmodDef_48 := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold IsPrimeSpectrumIdealNormIdealLtPred10
  simp only [zmodDef_48, abelian_heights_eq_of_prime_spectrum_lem_12]

end Arithmetic2.WittSubspaceNs82
