import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.ArtinGalois.DeductionCardEq198

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem lseries_card_eq_lem {K : Type} [Field K] [NumberField K] (c : ZetaLSeriesNs6 K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.cardDef_4 s * c.lseriesCoeffDef s) s =
      Core.logDef_58 0 (nrRealPlaces K - c.inf_place_fld.card + nrComplexPlaces K)
        (c.inf_place_fld.card + nrComplexPlaces K) 1 s - LSeries c.primeSpectrumIdealNormIdealDef s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have derivSumDef_2 : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have h_diff_hyp_78 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (derivSumDef_2 h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have h_eq_hyp_9734 : (fun s => c.cardDef_4 s * c.lseriesCoeffDef s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.inf_place_fld.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.inf_place_fld.card + nrComplexPlaces K)) * c.lseriesCoeffDef s := by
    funext z
    rw [card_eq_lem_198]
  rw [h_eq_hyp_9734]
  have norm_le_lem := pow_ne_zero (nrRealPlaces K - c.inf_place_fld.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have matrix_linear_le_lem_1332 := pow_ne_zero (c.inf_place_fld.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (derivSumDef_2 h0).pow (nrRealPlaces K - c.inf_place_fld.card + nrComplexPlaces K)
  have h_le_hyp_2858 := h_diff_hyp_78.pow (c.inf_place_fld.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.inf_place_fld.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.inf_place_fld.card + nrComplexPlaces K))
      (g := c.lseriesCoeffDef) s (mul_ne_zero norm_le_lem matrix_linear_le_lem_1332) (ZetaLSeriesNs6.lseries_deriv_ne_zero_lem c hs) (dA.mul h_le_hyp_2858)
      (ZetaLSeriesNs6.diff_prop_lem_28 c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.inf_place_fld.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.inf_place_fld.card + nrComplexPlaces K))
      s norm_le_lem matrix_linear_le_lem_1332 dA h_le_hyp_2858, logDeriv_fun_pow (derivSumDef_2 h0), logDeriv_fun_pow h_diff_hyp_78]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.lseriesCoeffDef s = -LSeries c.primeSpectrumIdealNormIdealDef s := by
    rw [logDeriv_apply, ← ZetaLSeriesNs6.lseries_deriv_eq_lem c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.logDef_58, sub_eq_add_neg]

end

end ArtinGaloisNs2122
end Deduction
