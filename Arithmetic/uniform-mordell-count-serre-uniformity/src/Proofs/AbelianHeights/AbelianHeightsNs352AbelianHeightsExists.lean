module

public import Proofs.AbelianHeights.AbelianHeightsNs352AbelianHeightsEqPart5

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open IsDedekindDomain NumberField Polynomial

theorem abelian_heights_exists_of_prime_spectrum_lem (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : ∃ g, IsPrimeSpectrumPropPred4 F S g :=
  ⟨max (discr F).natAbs (∏ v ∈ S, Ideal.absNorm v.asIdeal),
    (le_max_left _ _).trans Nat.lt_two_pow_self.le, (le_max_right _ _).trans Nat.lt_two_pow_self.le⟩

theorem coeff_nat_deg_lt_lem_6 : IsPolyCoeffNatDegExistsPred4 1 3 (2 / 3 : ℚ) := by
  refine ⟨C 3 * X + C (-2), fun h => ?_, natDegree_linear_le, fun i => ?_, ?_⟩
  · simpa using congrArg (fun P : ℤ[X] => P.coeff 0) h
  · rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  · rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
    norm_num

theorem abelian_heights_prop_lem_80 {m : ℕ → ℕ → ℕ} (h : PrimeSpectrumFinrankNcardStruct m) :
    PrimeSpectrumPrimeAbsStruct := fun F _ _ S => by
  obtain ⟨g, hg⟩ := abelian_heights_exists_of_prime_spectrum_lem F S
  exact Set.finite_of_encard_le_coe (h F S g hg)

end Corollaries.AbelianHeightsNs352
