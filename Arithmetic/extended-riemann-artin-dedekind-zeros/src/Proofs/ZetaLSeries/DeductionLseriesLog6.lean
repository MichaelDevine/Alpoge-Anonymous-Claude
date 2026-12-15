import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionSumMem1010

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma lseries_log_prop_lem_6 {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have core_arithmetic_le_lem_1142 : n ≠ 0 := by omega
    simp only [LSeries.term, core_arithmetic_le_lem_1142, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem dedekind_zeta_prod_mem_lem (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).lseriesCoeffDef s := by
  have hsum : ∀ ψ ∈ card_sum_dvd_lem K L,
      LSeriesSummable (fun n ↦ (artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ lseries_log_prop_lem_6 (ZetaLSeriesNs6.lseries_prop_lem _ hs)
  rw [ZetaLSeriesNs2.dedekind_zeta_lseries_log_eq_lem hs,
    Finset.prod_congr rfl (fun ψ _ ↦ ZetaLSeriesNs6.lseries_log_eq_lem_2 (artinGaloisDef_146 hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← sum_mem_lem_1010 hr hab n]

end

end ArtinGaloisNs2122
end Deduction
