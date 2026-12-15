import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

private lemma ideal_coeff_sum_mem_lem (c : ZetaLSeriesNs6 K) (n : ℕ) :
    c.coeff n = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I := by
  unfold ZetaLSeriesNs6.coeff
  exact finsum_mem_eq_finite_toFinset_sum _ _

private lemma card_eq_lem_10 (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset.card :=
  Nat.card_eq_card_finite_toFinset _

theorem ideal_norm_ideal_card_eq_lem (n : ℕ) :
    (mvpoly_poly_eq_lem K).coeff n = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [ideal_coeff_sum_mem_lem, card_eq_lem_10]
  simp [ZetaLSeriesNs6.mvpoly_poly_eq_lem]

theorem dedekind_zeta_eq_lem_8 (s : ℂ) : (mvpoly_poly_eq_lem K).lseriesCoeffDef s = dedekindZeta K s := by
  simp only [ZetaLSeriesNs6.lseriesCoeffDef, dedekindZeta]
  congr 1
  funext n
  exact ideal_norm_ideal_card_eq_lem n

theorem zeta_lseries_eq_lem_20 (s : ℂ) :
    (mvpoly_poly_eq_lem K).cardDef_4 s = Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K := by
  simp [ZetaLSeriesNs6.cardDef_4, ZetaLSeriesNs6.mvpoly_poly_eq_lem]

theorem ideal_norm_ideal_card_le_lem_6 : (mvpoly_poly_eq_lem K).IdealSuppSchemeStruct := fun _ _ _ => rfl

theorem coeff_norm_le_lem_4 (c : ZetaLSeriesNs6 K) (n : ℕ) :
    ‖c.coeff n‖ ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
  rw [ideal_coeff_sum_mem_lem, card_eq_lem_10]
  calc ‖∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I‖
      ≤ ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, ‖c.toFun I‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun I _ => c.norm_le_one I
    _ = _ := by simp

theorem polynomial_rings_eq_lem_70 (c : ZetaLSeriesNs6 K) : c.coeff 1 = 1 := by
  have hs : {I : Ideal (𝓞 K) | Ideal.absNorm I = 1} = {⊤} :=
    Set.ext fun _ => Ideal.absNorm_eq_one_iff
  show ∑ᶠ I ∈ {I : Ideal (𝓞 K) | Ideal.absNorm I = 1}, c.toFun I = 1
  rw [hs, finsum_mem_singleton, c.map_top]

end ZetaLSeriesNs6

end Deduction
