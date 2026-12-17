module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Polynomial.PolyPowerSeriesComplex3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open AuxNs6286 EisensteinSeries ModularForm

theorem aux_lem_30435 : auxDef_2218 := by
  refine ⟨![fun q => complexSumDef_41 3 240 q ^ 3, fun q => complexSumDef_41 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (powerSeriesDef_16 3 240 ^ 3),
      fun n => PowerSeries.coeff n (powerSeriesDef_16 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact power_series_complex_of_norm_lem (k := 3) (by norm_num) 240 3 hq
    · exact power_series_complex_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · change complexSumDef_41 3 240 _ ^ 3 = _ * complexSumDef_41 3 240 _ ^ 3
      rw [aux_eq_lem_1516, aux_eq_lem_1516, complex_eq_lem_580 E₄ γ τ]
      ring
    · change complexSumDef_41 5 (-504) _ ^ 2 = _ * complexSumDef_41 5 (-504) _ ^ 2
      rw [aux_eq_lem_4507, aux_eq_lem_4507, complex_eq_lem_580 E₆ γ τ]
      ring
  · intro i Y hY h_step_40752 q hq
    fin_cases i
    · refine (norm_le_of_complex_exp_lem (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY h_step_40752
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold auxDef_763
      push_cast
      norm_num [Nat.factorial]
    · refine (norm_le_of_complex_exp_lem (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY h_step_40752
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      unfold auxDef_763
      push_cast
      norm_num [Nat.factorial]
  · intro D c hc
    refine complex_norm_eq_zero_lem (u0 := fun q => complexSumDef_41 3 240 q ^ 3)
      (u1 := fun q => complexSumDef_41 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine complex_norm_eq_zero_lem_6
        (a := fun n => ((PowerSeries.coeff n (powerSeriesDef_16 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => power_series_complex_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [power_series_coeff_eq_lem_12] at h0
    · refine complex_norm_eq_zero_lem_6
        (a := fun n => ((PowerSeries.coeff n (powerSeriesDef_16 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (powerSeriesDef_16 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [power_series_coeff_eq_lem_12, power_series_coeff_eq_lem_3, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (power_series_complex_of_norm_lem (k := 3) (by norm_num) 240 3 hq).sub
          ((power_series_complex_of_norm_lem (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end AuxNs3019
