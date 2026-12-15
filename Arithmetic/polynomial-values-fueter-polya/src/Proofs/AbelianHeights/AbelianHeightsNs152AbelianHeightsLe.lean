module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumStruct10

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain

private theorem abelian_heights_le_of_prime_spectrum_val_lem_4 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y z : F} (hy : y ≠ 0) (hz : z ≠ 0)
    (h : v.valuation F z ≤ v.valuation F y) : min (valPrimeSpectrumDef_6 v x) (valPrimeSpectrumDef_6 v y) ≤ valPrimeSpectrumDef_6 v z := by
  have diff_on_diff_exists_lem_8 : (v.valuation F z).log ≤ (v.valuation F y).log :=
    (WithZero.log_le_log ((map_ne_zero _).mpr hz) ((map_ne_zero _).mpr hy)).2 h
  exact (min_le_right _ _).trans (by unfold valPrimeSpectrumDef_6; exact neg_le_neg diff_on_diff_exists_lem_8)

theorem abelian_heights_ne_zero_lem_100 : PrimeSpectrumStruct4 := by
  intro F _ _ v x y hx hy hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hvx : v.valuation F x ≠ 0 := (map_ne_zero _).mpr hx
  have hvy : v.valuation F y ≠ 0 := (map_ne_zero _).mpr hy
  constructor
  · rcases le_total (v.valuation F x) (v.valuation F y) with h | h
    · exact abelian_heights_le_of_prime_spectrum_val_lem_4 v hy hd
        ((Valuation.map_sub _ x y).trans (max_eq_right h).le)
    · rw [min_comm]
      exact abelian_heights_le_of_prime_spectrum_val_lem_4 v hx hd
        ((Valuation.map_sub _ x y).trans (max_eq_left h).le)
  · intro coeff_ne_zero_of_val_lem
    have hne' : v.valuation F x ≠ v.valuation F y := fun h => coeff_ne_zero_of_val_lem (by unfold valPrimeSpectrumDef_6; rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · have diff_on_diff_exists_lem_8 := (WithZero.log_lt_log hvx hvy).2 h
      rw [min_eq_right (by unfold valPrimeSpectrumDef_6; exact (neg_lt_neg diff_on_diff_exists_lem_8).le)]
      unfold valPrimeSpectrumDef_6
      rw [Valuation.map_sub_eq_of_lt_right _ h]
    · have diff_on_diff_exists_lem_8 := (WithZero.log_lt_log hvy hvx).2 h
      rw [min_eq_left (by unfold valPrimeSpectrumDef_6; exact (neg_lt_neg diff_on_diff_exists_lem_8).le)]
      unfold valPrimeSpectrumDef_6
      rw [Valuation.map_sub_eq_of_lt_left _ h]

end Arithmetic2.AbelianHeightsNs152
