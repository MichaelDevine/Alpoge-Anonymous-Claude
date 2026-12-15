import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionZetaLseriesSum
import Proofs.ZetaLSeries.DeductionFinPlaceAbs
import Proofs.ZetaLSeries.DeductionLseriesLog
import Proofs.ZetaLSeries.DeductionLseriesNormLe

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem zeta_lseries_prop_of_dedekind_zeta_prod_lem {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * primeSpectrumIdealNormIdealDef_12 N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ lseries_log_prop_lem χ hs
  have h_eq_hyp_9734 : (fun n : ℕ ↦ (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, zeta_lseries_prop_of_sum_lem (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [h_eq_hyp_9734, LSeries_add (LSeriesSummable.sum hsum) (lseries_log_prop_lem_2 hN hs0),
      LSeries_sum hsum]
  rw [ZetaLSeriesNs2.dedekind_zeta_lseries_log_eq_lem hs, lseries_log_eq_lem_4 hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (lseries_log_eq_lem χ hs).symm

end SchemeSetting

end Deduction
