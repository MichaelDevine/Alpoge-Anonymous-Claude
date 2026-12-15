import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionIdealCoeffSum

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

theorem exp_norm_le_lem_112 (hFE : DedekindZetaDiscrDiffStruct) (hO : DiffExpNormStruct) (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ s : ℂ, ‖mvpolyPolyMatrixDef_100 hFE K s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set D : ℝ := |(discr K : ℝ)| with h_step_hyp_8568
  have hD1 : (1 : ℝ) ≤ D := by
    rw [h_step_hyp_8568, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  have ha : ((D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set ℓ : ℝ := Real.log D with hℓ
  have h_step_hyp_7750 : 0 ≤ ℓ := Real.log_nonneg hD1
  set h_poly_hyp_58 : ℂ → ℂ := fun s => ((D : ℝ) : ℂ) ^ (-(s / 2)) * mvpolyPolyMatrixDef_100 hFE K s with h_step_hyp_19986
  have hdiff : Differentiable ℂ h_poly_hyp_58 := by
    intro s
    refine DifferentiableAt.mul ?_ (diff_eq_lem_56 hFE K s)
    exact DifferentiableAt.const_cpow ((differentiableAt_id.div_const 2).neg) (Or.inl ha)
  have hmul : ∀ s : ℂ, ((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2) = 1 := by
    intro s
    rw [Complex.cpow_neg]
    refine inv_mul_cancel₀ ?_
    rw [Complex.cpow_def_of_ne_zero ha]
    exact Complex.exp_ne_zero _
  have heq : ∀ s : ℂ, 1 < s.re →
      h_poly_hyp_58 s = s * (s - 1) * (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).cardDef_4 s * (ZetaLSeriesNs6.mvpoly_poly_eq_lem K).lseriesCoeffDef s := by
    intro s hs
    simp only [h_step_hyp_19986]
    rw [dedekind_zeta_discr_abs_eq_lem hFE K hs, ZetaLSeriesNs6.zeta_lseries_eq_lem_20, ZetaLSeriesNs6.dedekind_zeta_eq_lem_8]
    have h1 := hmul s
    calc ((D : ℝ) : ℂ) ^ (-(s / 2)) * (s * (s - 1) * ((D : ℝ) : ℂ) ^ (s / 2) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s)
        = (((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2)) * (s * (s - 1) *
          (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s) := by
          ring
      _ = _ := by rw [h1, one_mul]
  obtain ⟨C₀, hC₀⟩ := hO K (ZetaLSeriesNs6.mvpoly_poly_eq_lem K) h_poly_hyp_58 hdiff heq
  set C₁ : ℝ := max C₀ 1 with hC₁
  have h_le_hyp_10612 : (1 : ℝ) ≤ C₁ := le_max_right _ _
  have h_le_hyp_3296 : (0 : ℝ) ≤ C₁ := zero_le_one.trans h_le_hyp_10612
  have hb₁ : ∀ s : ℂ, ‖h_poly_hyp_58 s‖ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
    intro s
    have ht : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
    calc ‖h_poly_hyp_58 s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) := hC₀ s
      _ ≤ C₁ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_3296
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  refine ⟨C₁ * Real.exp ℓ + C₁ + ℓ, fun s => ?_⟩
  set t : ℝ := ‖s‖ ^ (3 / 2 : ℝ) with h_step_hyp_45322
  have ht : 0 ≤ t := Real.rpow_nonneg (norm_nonneg s) _
  have hst : ‖s‖ ≤ 1 + t := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one] at this
      linarith
  have core_arithmetic_eq_of_has_deriv_lem_2 : (s / 2).re ≤ 1 + t := by
    have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h2 : (s / 2).re = s.re / 2 := by simp
    rw [h2]
    have := norm_nonneg s
    linarith
  have hsplit : mvpolyPolyMatrixDef_100 hFE K s = ((D : ℝ) : ℂ) ^ (s / 2) * h_poly_hyp_58 s := by
    simp only [h_step_hyp_19986]
    rw [← mul_assoc, mul_comm (((D : ℝ) : ℂ) ^ (s / 2)), hmul s, one_mul]
  have deriv_coeff_nat_deg_le_lem_6 : ‖((D : ℝ) : ℂ) ^ (s / 2)‖ ≤ Real.exp ℓ * Real.exp (ℓ * t) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0, Real.rpow_def_of_pos hD0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← hℓ]
    nlinarith
  have h_step_hyp_4904 : 0 ≤ C₁ * Real.exp ℓ := mul_nonneg h_le_hyp_3296 (Real.exp_pos _).le
  rw [hsplit, norm_mul]
  calc ‖((D : ℝ) : ℂ) ^ (s / 2)‖ * ‖h_poly_hyp_58 s‖
      ≤ (Real.exp ℓ * Real.exp (ℓ * t)) * (C₁ * Real.exp (C₁ * t)) :=
        mul_le_mul deriv_coeff_nat_deg_le_lem_6 (hb₁ s) (norm_nonneg _) (by positivity)
    _ = (C₁ * Real.exp ℓ) * Real.exp ((ℓ + C₁) * t) := by
        rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * Real.exp ℓ + C₁ + ℓ) * Real.exp ((C₁ * Real.exp ℓ + C₁ + ℓ) * t) := by
        refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by linarith)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)

end ZetaLSeriesNs2

end Deduction
