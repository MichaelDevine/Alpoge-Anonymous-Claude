module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.ArtinGalois.CorollariesArtinGaloisPrime
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsIdeal
public import Proofs.ArtinGalois.ConvexMeasureNs62IdealPrime12
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsPrime
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsLtPart2

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField

theorem abelian_heights_eq_lem_3236 : PrimeSpectrumGaloisDiscrStruct := by
  intro F L _ _ _ _ _ l w prop_fld_480 hl hdisc hw
  obtain ⟨P, h_le_hyp_7330, h_sum_eq_zero_hyp⟩ := prime_spectrum_ideal_lt_of_discr_prime_lem hl hdisc
  obtain ⟨a, h_supp_mem_hyp_66⟩ := ideal_val_iff_of_prime_spectrum_galois_lem hl w hw prop_fld_480 P h_le_hyp_7330
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have h_step_hyp_30152 : valPrimeSpectrumDef_6 P (π : F) = 1 := by
    simp [valPrimeSpectrumDef_6, hπ]
  have key := abelian_heights_prop_of_prime_spectrum_ideal_lem_6 a w P h_supp_mem_hyp_66 (π : F)
  rw [h_step_hyp_30152, mul_one] at key
  have h_step_hyp_55148 := abelian_heights_lt_of_prime_spectrum_lem_4 w
  have h_dvd_hyp_104 : ¬ (primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w : ℤ) ∣ valPrimeSpectrumDef_6 w (a π) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w := by exact_mod_cast h_step_hyp_55148
    have h1 : (P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m = 1 := by
      rw [hm] at key
      have : (primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w : ℤ) * 1 =
          (primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w : ℤ) * ((P.asIdeal.ramificationIdx (𝓞 ℚ) : ℤ) * m) := by
        linear_combination key
      exact (mul_left_cancel₀ hpos.ne' this).symm
    have h2 := Int.eq_one_of_mul_eq_one_right (by positivity) h1
    omega
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.IsIntegral.under_ne_bot (𝓞 ℚ) w.ne_bot⟩
  have hwv : Corollaries.IsPrimeSpectrumIdealPrimeSpectrumEqPred w v := rfl
  obtain ⟨σ, hσ, coeff_ne_zero_of_val_lem⟩ := Corollaries.artin_galois_prop_of_prime_spectrum_galois_lem_8 hwv (a π) h_dvd_hyp_104
  exact ⟨σ, a, hσ, fun h => coeff_ne_zero_of_val_lem (RingHom.congr_fun h π)⟩

end Corollaries.ConvexMeasureNs62
