import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly
import Proofs.ZetaLSeries.DeductionZetaLseriesEqPart3
import Proofs.ZetaLSeries.DeductionExpNormLePart2
import Proofs.ZetaLSeries.DeductionDiscrAbsNe
import Proofs.ZetaLSeries.DeductionZetaLseriesEqPart4

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

private lemma diff_prop_lem {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun t : ℂ ↦ (Gammaℝ t)⁻¹)⁻¹ = Gammaℝ := by
    funext t
    simp
  rwa [he] at h

private lemma deriv_eq_lem_744 {s : ℂ} (hs : 0 < s.re) :
    deriv Gammaℂ s / Gammaℂ s = logDeriv Gammaℝ s + logDeriv Gammaℝ (s + 1) := by
  have hs1 : 0 < (s + 1).re := by simp; linarith
  have h_eq_hyp_9734 : Gammaℂ = Gammaℝ * (Gammaℝ ∘ fun t : ℂ ↦ t + 1) := by
    funext t
    simp [Gammaℝ_mul_Gammaℝ_add_one]
  have hg : DifferentiableAt ℂ (fun t : ℂ ↦ t + 1) s := by fun_prop
  rw [← logDeriv_apply, h_eq_hyp_9734, logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hs)
    (by simpa using Gammaℝ_ne_zero_of_re_pos hs1) (diff_prop_lem hs)
    ((diff_prop_lem hs1).comp s hg)]
  have hc := logDeriv_comp (f := Gammaℝ) (g := fun t : ℂ ↦ t + 1)
    (diff_prop_lem hs1) hg
  rw [hc]
  simp

theorem discr_abs_prop_lem (hL : Statement2) (hFE : DedekindZetaDiscrDiffStruct) (hO : DiffExpNormStruct) (K : Type) [Field K]
    [NumberField K] :
    Core.IsLseriesDiffExpExistsPred (mvpolyPolyMatrixDef_100 hFE K) (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) 1
      (nrRealPlaces K + nrComplexPlaces K) (nrComplexPlaces K) |(discr K : ℝ)| := by
  refine ⟨diff_eq_lem_56 hFE K, exp_norm_le_lem_112 hFE hO K, fun s h ↦ zeta_lseries_eq_lem_46 hL hFE K h,
    ?_, ?_, ?_⟩
  · have hd : discr K ≠ 0 := discr_ne_zero K
    have h1 : (1 : ℤ) ≤ |discr K| := Int.one_le_abs hd
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · intro n
    have hrank := card_add_two_mul_card_eq_rank K
    rw [Complex.norm_real, Real.norm_of_nonneg (finrank_le_lem_152 n)]
    refine (finrank_le_lem_168 n).trans (le_of_eq ?_)
    rw [← hrank]
    push_cast
    ring
  · intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [logDeriv_apply, lseries_discr_deriv_eq_lem hFE K hs, deriv_eq_lem_744 hs0, ← logDeriv_apply]
    unfold Core.logDef_58
    push_cast
    ring

theorem zeta_lseries_prop_lem_8 (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K] :
    Core.GaloisCardValStruct (mvpolyPolyMatrixDef_100 hFE K) := by
  intro s
  rw [dedekind_zeta_discr_abs_lt_lem hFE K, zeta_lseries_eq_lem_30 hFE K, Complex.norm_conj]

end ZetaLSeriesNs2

end Deduction
