import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLseriesNormLe

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

variable (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K]

private lemma discr_abs_ne_zero_lem_4 (K : Type) [Field K] [NumberField K] :
    (((|(discr K : ℝ)| : ℝ) : ℂ)) ≠ 0 :=
  ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))

private lemma zeta_lseries_ne_zero_lem_12 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  intro h
  have h2 := ((cpow_eq_zero_iff _ _).mp h).1
  have : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact this h2

private lemma diff_eq_lem_92 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have e : (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by funext z; simp
  rwa [e] at h

private lemma diff_eq_lem_76 {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℂ s := by
  have h := (differentiable_Gammaℂ_inv s).inv (inv_ne_zero (zeta_lseries_ne_zero_lem_12 hs))
  have e : (fun z ↦ (Gammaℂ z)⁻¹)⁻¹ = Gammaℂ := by funext z; simp
  rwa [e] at h

theorem zeta_lseries_ne_zero_lem {s : ℂ} (hs : 1 < s.re) : mvpolyPolyMatrixDef_100 hFE K s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hA : (((|(discr K : ℝ)| : ℝ) : ℂ)) ^ (s / 2) ≠ 0 := fun h ↦
    discr_abs_ne_zero_lem_4 K ((cpow_eq_zero_iff _ _).mp h).1
  rw [dedekind_zeta_discr_abs_eq_lem hFE K hs]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) hA)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs0))) (pow_ne_zero _ (zeta_lseries_ne_zero_lem_12 hs0)))
    (dedekind_zeta_lseries_deriv_ne_zero_lem (K := K) hs)

theorem lseries_discr_deriv_eq_lem {s : ℂ} (hs : 1 < s.re) :
    deriv (mvpolyPolyMatrixDef_100 hFE K) s / mvpolyPolyMatrixDef_100 hFE K s = 1 / s + 1 / (s - 1) +
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) + nrRealPlaces K * (deriv Gammaℝ s / Gammaℝ s) +
      nrComplexPlaces K * (deriv Gammaℂ s / Gammaℂ s) -
      LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) s := by
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  set a : ℂ := (((|(discr K : ℝ)| : ℝ) : ℂ)) with h_step_hyp_7092
  have ha : a ≠ 0 := discr_abs_ne_zero_lem_4 K
  have hA : a ^ (s / 2) ≠ 0 := fun h ↦ ha ((cpow_eq_zero_iff _ _).mp h).1
  have h_step_hyp_61504 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have val_fld_656 : Gammaℂ s ≠ 0 := zeta_lseries_ne_zero_lem_12 hs0
  have hB : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ h_step_hyp_61504
  have hC : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ val_fld_656
  have IsConvexMeasureExistsPred82 : dedekindZeta K s ≠ 0 := dedekind_zeta_lseries_deriv_ne_zero_lem (K := K) hs
  have d0 : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have d1 : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s := differentiableAt_id.sub_const 1
  have dA : DifferentiableAt ℂ (fun z : ℂ ↦ a ^ (z / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (Or.inl ha)
  have h_eq_hyp_2936 := diff_eq_lem_92 hs0
  have h_eq_hyp_4610 := diff_eq_lem_76 hs0
  have h_le_hyp_2858 : DifferentiableAt ℂ (fun z ↦ Gammaℝ z ^ nrRealPlaces K) s := h_eq_hyp_2936.pow _
  have discrDef_14 : DifferentiableAt ℂ (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) s := h_eq_hyp_4610.pow _
  have derivDef_74 : DifferentiableAt ℂ (dedekindZeta K) s := dedekind_zeta_diff_prop_lem (K := K) hs
  have hopen : {z : ℂ | 1 < z.re} ∈ nhds s :=
    IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hs
  have heq : mvpolyPolyMatrixDef_100 hFE K =ᶠ[nhds s] (fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) *
      (fun z : ℂ ↦ a ^ (z / 2)) * (fun z ↦ Gammaℝ z ^ nrRealPlaces K) *
      (fun z ↦ Gammaℂ z ^ nrComplexPlaces K) * dedekindZeta K := by
    filter_upwards [hopen] with z hz
    rw [dedekind_zeta_discr_abs_eq_lem hFE K hz]
    rfl
  rw [← logDeriv_apply, (logDeriv_congr_nhds heq).eq_of_nhds]
  have polynomial_rings_not_lem_24 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1)) s ≠ 0 := mul_ne_zero h0 h1
  have convexMeasureDef_106 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2))) s ≠ 0 :=
    mul_ne_zero polynomial_rings_not_lem_24 hA
  have polynomial_rings_le_lem_1608 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K)) s ≠ 0 := mul_ne_zero convexMeasureDef_106 hB
  have polynomial_rings_le_lem_1756 : ((fun z : ℂ ↦ z) * (fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ a ^ (z / 2)) *
      (fun z ↦ Gammaℝ z ^ nrRealPlaces K) * (fun z ↦ Gammaℂ z ^ nrComplexPlaces K)) s ≠ 0 :=
    mul_ne_zero polynomial_rings_le_lem_1608 hC
  have core_arithmetic_exists_lem_182 := d0.mul d1
  have matrix_linear_ne_zero_lem_334 := core_arithmetic_exists_lem_182.mul dA
  have core_arithmetic_exists_lem_1208 := matrix_linear_ne_zero_lem_334.mul h_le_hyp_2858
  have polynomial_rings_eq_lem_2634 := core_arithmetic_exists_lem_1208.mul discrDef_14
  rw [logDeriv_mul s polynomial_rings_le_lem_1756 IsConvexMeasureExistsPred82 polynomial_rings_eq_lem_2634 derivDef_74, logDeriv_mul s polynomial_rings_le_lem_1608 hC core_arithmetic_exists_lem_1208 discrDef_14, logDeriv_mul s convexMeasureDef_106 hB matrix_linear_ne_zero_lem_334 h_le_hyp_2858,
    logDeriv_mul s polynomial_rings_not_lem_24 hA core_arithmetic_exists_lem_182 dA]
  rw [logDeriv_mul s h0 h1 d0 d1]
  rw [logDeriv_fun_pow h_eq_hyp_2936, logDeriv_fun_pow h_eq_hyp_4610]
  have e0 : logDeriv (fun z : ℂ ↦ z) s = 1 / s := logDeriv_id' s
  have e1 : logDeriv (fun z : ℂ ↦ z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    simp
  have eA : logDeriv (fun z : ℂ ↦ a ^ (z / 2)) s =
      ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun z : ℂ ↦ a ^ (z / 2)) (a ^ (s / 2) * Complex.log a * (1 / 2)) s :=
      ((hasDerivAt_id s).div_const 2).const_cpow (Or.inl ha)
    rw [logDeriv_apply, hd.deriv, ofReal_div, ofReal_log (abs_nonneg _), ← h_step_hyp_7092]
    push_cast
    field_simp
  have eZ : logDeriv (dedekindZeta K) s = -LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 K n : ℂ)) s := by
    rw [logDeriv_apply, ← dedekind_zeta_lseries_deriv_eq_lem (K := K) hs]
    ring
  rw [e0, e1, eA, eZ, logDeriv_apply, logDeriv_apply]
  ring

end ZetaLSeriesNs2

end Deduction
