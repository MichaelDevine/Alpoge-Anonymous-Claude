module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField IsDedekindDomain

namespace AbelianHeightsNs218

variable {F : Type} [Field F] [NumberField F]

theorem prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem abelian_heights_le_lem_490 (g : (𝓞 F)[X]) (x : F) : 0 ≤ IsMvpolyPolyPrimeSpectrumLtPred2 g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => prime_spectrum_fin_place_ideal_norm_ne_zero_lem v) (Nat.cast_nonneg _)

theorem discr_abs_le_lem_10 : 0 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem mvpoly_poly_eq_lem_2038 (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end AbelianHeightsNs218

theorem abelian_heights_eq_lem_908 : AbelianHeightsNs218 := fun _ _ _ =>
  ⟨AbelianHeightsNs218.abelian_heights_le_lem_490, AbelianHeightsNs218.discr_abs_le_lem_10, AbelianHeightsNs218.mvpoly_poly_eq_lem_2038⟩

end Arithmetic2.LinearRecurrenceNs154
