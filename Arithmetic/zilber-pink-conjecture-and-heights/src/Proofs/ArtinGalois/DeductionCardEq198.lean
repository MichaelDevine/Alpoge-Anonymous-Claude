import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.CoreArithmetic.DeductionCardEq182
import Proofs.ArtinGalois.DeductionCardNe12

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem card_eq_lem_198 {K : Type} [Field K] [NumberField K] (c : ZetaLSeriesNs6 K) (s : ℂ) :
    c.cardDef_4 s = Gammaℝ s ^ (nrRealPlaces K - c.inf_place_fld.card + nrComplexPlaces K) *
      Gammaℝ (s + 1) ^ (c.inf_place_fld.card + nrComplexPlaces K) := by
  unfold ZetaLSeriesNs6.cardDef_4
  rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
  ring

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prod_mem_lem_114 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a) (s : ℂ) :
    ∏ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).cardDef_4 s =
      Gammaℝ s ^ nrRealPlaces L * Gammaℂ s ^ nrComplexPlaces L := by
  simp_rw [card_eq_lem_198]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, ← mul_assoc, ← pow_add]
  have hcard : (card_sum_dvd_lem K L).card = Nat.card Gal(L/K) := card_eq_lem_182 hab
  have hS := card_sum_mem_lem_44 hr hab
  have hle : ∀ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).inf_place_fld.card ≤ nrRealPlaces K := fun ψ _ => by
    classical
    convert Finset.card_le_univ (artinGaloisDef_146 hr ψ).inf_place_fld
  have hfin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have IsPolyCoeffNatDegLePred6 : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have h_eq_hyp_8870 : Nat.card Gal(L/K) = Module.finrank K L := IsGalois.card_aut_eq_finrank K L
  have hK := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hL := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
  have h2 : ∑ ψ ∈ card_sum_dvd_lem K L, ((artinGaloisDef_146 hr ψ).inf_place_fld.card + nrComplexPlaces K) =
      nrComplexPlaces L := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hcard, hS]
  have h_eq_hyp_8490 : ∑ ψ ∈ card_sum_dvd_lem K L, ((nrRealPlaces K - (artinGaloisDef_146 hr ψ).inf_place_fld.card +
      nrComplexPlaces K) + (artinGaloisDef_146 hr ψ).inf_place_fld.card) =
      Nat.card Gal(L/K) * (nrRealPlaces K + nrComplexPlaces K) := by
    rw [Finset.sum_congr rfl (g := fun _ => nrRealPlaces K + nrComplexPlaces K)
      (fun ψ hψ => by have := hle ψ hψ; omega), Finset.sum_const, smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at h_eq_hyp_8490
  have h1 : ∑ ψ ∈ card_sum_dvd_lem K L, (nrRealPlaces K - (artinGaloisDef_146 hr ψ).inf_place_fld.card +
      nrComplexPlaces K) = nrRealPlaces L + nrComplexPlaces L := by
    rw [← h_eq_hyp_8870] at IsPolyCoeffNatDegLePred6
    rw [← hK, ← hL] at IsPolyCoeffNatDegLePred6
    generalize ∑ ψ ∈ card_sum_dvd_lem K L, (nrRealPlaces K - (artinGaloisDef_146 hr ψ).inf_place_fld.card +
      nrComplexPlaces K) = X at h_eq_hyp_8490 ⊢
    generalize ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).inf_place_fld.card = S at h_eq_hyp_8490 hS
    generalize Nat.card Gal(L/K) = n at h_eq_hyp_8490 hS IsPolyCoeffNatDegLePred6
    generalize nrRealPlaces L = a at IsPolyCoeffNatDegLePred6 ⊢
    generalize nrComplexPlaces L = b at IsPolyCoeffNatDegLePred6 hS ⊢
    generalize nrRealPlaces K = c at IsPolyCoeffNatDegLePred6 h_eq_hyp_8490
    generalize nrComplexPlaces K = d at IsPolyCoeffNatDegLePred6 h_eq_hyp_8490 hS
    have e1 : (c + 2 * d) * n = n * c + 2 * (n * d) := by ring
    have e2 : n * (c + d) = n * c + n * d := by ring
    rw [e1] at IsPolyCoeffNatDegLePred6
    rw [e2] at h_eq_hyp_8490
    generalize n * c = core_arithmetic_le_lem_4224 at IsPolyCoeffNatDegLePred6 h_eq_hyp_8490
    generalize n * d = nd at IsPolyCoeffNatDegLePred6 h_eq_hyp_8490 hS
    omega
  rw [h1, h2]

end

end ArtinGaloisNs2122
end Deduction
