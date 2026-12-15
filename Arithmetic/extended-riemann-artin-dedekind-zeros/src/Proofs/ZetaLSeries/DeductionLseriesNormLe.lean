import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum
import Proofs.ZetaLSeries.DeductionLseriesIdealNorm
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly
import Proofs.WittSubspace.DeductionIdealCoeffSum
import Proofs.ZetaLSeries.DeductionLseriesDerivLog

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

private theorem lseries_norm_le_lem_2 (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem lseries_norm_prop_lem (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (lseries_norm_le_lem_2 d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem zeta_lseries_prop_of_lseries_norm_lem (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := lseries_norm_prop_lem d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (lseries_norm_le_lem_2 d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem finrank_norm_le_lem_14 (c : ZetaLSeriesNs6 K) (n : ℕ) :
    ‖c.primeSpectrumIdealNormIdealDef n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.norm_le_lem_810 n).trans (ZetaLSeriesNs2.finrank_le_lem_168 n)

theorem lseries_prop_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.primeSpectrumIdealNormIdealDef s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (lseries_norm_prop_lem _ _ (finrank_norm_le_lem_14 c) s hs)

theorem lseries_log_eq_lem_2 (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    c.lseriesCoeffDef s = exp (LSeries (fun n ↦ c.primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s) := by
  exact (ZetaLSeriesNs2.lseries_deriv_log_eq_lem c.polynomial_rings_eq_lem_70 (fun s hs ↦ c.lseries_coeff_eq_lem hs)
    (fun s hs ↦ c.lseries_prop_lem hs) c.log_coeff_sum_mem_lem hs).1

theorem lseries_deriv_ne_zero_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) : c.lseriesCoeffDef s ≠ 0 := by
  rw [lseries_log_eq_lem_2 c hs]
  exact Complex.exp_ne_zero _

theorem lseries_deriv_eq_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.lseriesCoeffDef s / c.lseriesCoeffDef s = LSeries c.primeSpectrumIdealNormIdealDef s := by
  exact (ZetaLSeriesNs2.lseries_deriv_log_eq_lem c.polynomial_rings_eq_lem_70 (fun s hs ↦ c.lseries_coeff_eq_lem hs)
    (fun s hs ↦ c.lseries_prop_lem hs) c.log_coeff_sum_mem_lem hs).2

theorem diff_prop_lem_28 (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.lseriesCoeffDef s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.lseries_coeff_le_lem (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem zeta_lseries_prop_of_lseries_finrank_lem (c : ZetaLSeriesNs6 K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.primeSpectrumIdealNormIdealDef s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact zeta_lseries_prop_of_lseries_norm_lem _ _ (finrank_norm_le_lem_14 c) s hs

end ZetaLSeriesNs6

namespace ZetaLSeriesNs2

variable {K : Type*} [Field K] [NumberField K]

private theorem dedekind_zeta_eq_lem_10 (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseriesCoeffDef :=
  funext fun s ↦ (ZetaLSeriesNs6.dedekind_zeta_eq_lem_8 s).symm

private theorem zeta_lseries_eq_lem_34 (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (primeSpectrumIdealNormIdealDef_6 K n : ℂ) = (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).primeSpectrumIdealNormIdealDef n :=
  (ZetaLSeriesNs6.prime_spectrum_ideal_norm_ideal_mem_lem_4 n).symm

private theorem zeta_lseries_eq_lem_82 (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) = (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).primeSpectrumIdealNormIdealDef :=
  funext (zeta_lseries_eq_lem_34 K)

theorem lseries_prop_lem_2 {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) s := by
  rw [zeta_lseries_eq_lem_82 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseries_prop_lem hs

theorem dedekind_zeta_lseries_log_eq_lem {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [zeta_lseries_eq_lem_34 K, dedekind_zeta_eq_lem_10 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseries_log_eq_lem_2 hs

theorem dedekind_zeta_lseries_deriv_ne_zero_lem {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekind_zeta_eq_lem_10 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseries_deriv_ne_zero_lem hs

theorem dedekind_zeta_lseries_deriv_eq_lem {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) s := by
  rw [dedekind_zeta_eq_lem_10 K, zeta_lseries_eq_lem_82 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseries_deriv_eq_lem hs

theorem dedekind_zeta_diff_prop_lem {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [dedekind_zeta_eq_lem_10 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).diff_prop_lem_28 hs

theorem zeta_lseries_prop_of_lseries_finrank_lem_2 {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [zeta_lseries_eq_lem_82 K]
  exact (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).zeta_lseries_prop_of_lseries_finrank_lem hs

end ZetaLSeriesNs2

end Deduction
