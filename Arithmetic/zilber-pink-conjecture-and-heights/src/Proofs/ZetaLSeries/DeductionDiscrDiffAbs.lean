import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K]

theorem discr_diff_abs_ne_zero_lem : Differentiable ℂ (discrAbsDef_2 hFE K) := by
  unfold discrAbsDef_2
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have := NumberField.discr_ne_zero K
    exact_mod_cast (abs_pos.mpr (by exact_mod_cast this : (discr K : ℝ) ≠ 0)).ne'
  refine (((ZetaLSeriesNs2.diff_eq_lem_56 hFE K).mul ?_).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
  intro s
  exact ((differentiable_id.neg.div_const (2 : ℂ)) s).const_cpow (Or.inl hd)

theorem zeta_lseries_eq_zero_lem_12 : discrAbsDef_2 hFE K 0 = 0 := by
  unfold discrAbsDef_2
  have h1 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
  have h2 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
  rw [h1, h2, inv_zero]
  have hr := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hr1 : nrRealPlaces K = 0
  · have norm_le_lem_480 : nrComplexPlaces K ≠ 0 := by omega
    rw [zero_pow norm_le_lem_480, mul_zero]
  · rw [zero_pow hr1, mul_zero, zero_mul]

theorem diff_ne_zero_lem_8 : Differentiable ℂ (zetaLseriesDef hFE K) := by
  unfold zetaLseriesDef
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (discr_diff_abs_ne_zero_lem hFE K).differentiableOn

theorem zeta_lseries_eq_lem_14 {s : ℂ} (hs : s ≠ 0) : zetaLseriesDef hFE K s = discrAbsDef_2 hFE K s / s := by
  unfold zetaLseriesDef
  rw [dslope_of_ne _ hs, slope_def_field, zeta_lseries_eq_zero_lem_12, sub_zero, sub_zero]

end SchemeSetting

end Deduction
