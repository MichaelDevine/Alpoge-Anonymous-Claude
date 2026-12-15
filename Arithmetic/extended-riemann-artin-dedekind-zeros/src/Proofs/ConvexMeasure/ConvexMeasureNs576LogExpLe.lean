module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs1488

theorem log_exp_le_lem_18 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, convexMeasureDef_68 β r < (P : ℕ) ∧ 3 * convexMeasureDef_756 h ≤ ((P : ℕ) : ℝ) * 2 ∧ 2 ≤ h * Real.exp (k₀ * η) ∧
      (∀ μ : ℝ, h * Real.exp (k₀ * η) < μ → μ ≤ 3 * h → μ ∈ matrix_linear_eq_lem_80 (P : ℕ)) ∧
      Real.exp (logDef_50 η * η) ≤ 3 ∧ (sc.n : ℝ) * Real.log (P : ℕ) ≤ Θ ∧
      2 * ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) * Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤
        ConvexMeasureNs1482.tendstoDef sc 1 * (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) := by
  refine ⟨10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc hN hR P hP
  have hE := hR.env
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have hβ := hN.val_fld_5168
  have h_le_hyp_2020 : 0 < h := hN.h_pos
  have hη := hN.val_fld_6058
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have h1 : (20 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]
      linarith [hN.prop_fld_1198]
    linarith [hR.prop_fld_358]
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have prop_fld_1586 : Θ ≤ sc.T := (le_self_pow₀ h_le_hyp_10286 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.prop_fld_1010
  have h_eq_hyp_1070 : sc.T ^ 10 ≤ h := hE.polynomial_rings_le_lem_1844
  have h_step_hyp_36452 : sc.T ≤ h := (le_self_pow₀ val_fld_5822 (by norm_num : (10 : ℕ) ≠ 0)).trans h_eq_hyp_1070
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith
  have h_le_hyp_9464 : h * sc.T ≤ sc.lo := (le_self_pow₀ h_le_hyp_4734 (by norm_num : (10 : ℕ) ≠ 0)).trans hE.convex_measure_le_lem_1784
  have h_le_hyp_11280 : h * 100 ≤ h * sc.T := mul_le_mul_of_nonneg_left h_le_hyp_13692 h_le_hyp_2020.le
  have h_lt_hyp_416 : sc.lo ≤ ((P : ℕ) : ℝ) := by
    have := (sc.computable_exists_lem_38 P hP).1
    exact_mod_cast this
  have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := by
    have := (sc.computable_exists_lem_38 P hP).2
    exact_mod_cast this
  have h_le_hyp_6778 : h * 100 ≤ ((P : ℕ) : ℝ) := by linarith
  have hEpos : 0 < Real.exp (k₀ * η) := Real.exp_pos _
  have h_step_hyp_336 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_le_hyp_7238 : 1 ≤ Real.exp (k₀ * η) * sc.T := by
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := h_step_hyp_336.symm
      _ ≤ Real.exp (k₀ * η) * sc.T :=
        mul_le_mul_of_nonneg_left (hR.exp_le_of_log_lem_10.trans prop_fld_1586) hEpos.le
  have val_fld_6406 : sc.T * sc.T ≤ h := by
    have := pow_le_pow_right₀ val_fld_5822 (show 2 ≤ 10 by norm_num)
    nlinarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : sc.T ≤ h * Real.exp (k₀ * η) := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * (Real.exp (k₀ * η) * sc.T) := mul_le_mul_of_nonneg_left h_le_hyp_7238 h_lt_hyp_1728.le
      _ = (sc.T * sc.T) * Real.exp (k₀ * η) := by ring
      _ ≤ h * Real.exp (k₀ * η) := mul_le_mul_of_nonneg_right val_fld_6406 hEpos.le
  have h_log_le_hyp_12 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
    have := Real.log_le_log hP0 h_step_hyp_49020
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)).trans hE.log_le_fld_74
  refine ⟨?_, ?_, by linarith, ?_, ?_, h_log_le_hyp_12, ?_⟩
  · have : ((convexMeasureDef_68 β r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hR.val_fld_5334]
    exact_mod_cast this
  · unfold convexMeasureDef_756
    linarith
  · intro μ h1 h2
    rw [w.matrix_linear_mem_lem_64.1]
    exact ⟨by linarith, by linarith⟩
  · have h_step_hyp_56530 : η ≤ 1 / 2000 := by linarith [hN.prop_fld_1322, hN.prop_fld_1198]
    have hk : ((logDef_50 η : ℤ) : ℝ) *  η ≤ Real.log 2 + η := by
      have hc := Int.ceil_lt_add_one   (Real.log 2 / η)
      unfold logDef_50
      calc ((⌈Real.log 2 / η⌉ : ℤ)     : ℝ) * η ≤ (Real.log 2 / η + 1) * η :=
            mul_le_mul_of_nonneg_right hc.le hη.le
        _ = Real.log 2 + η := by rw    [add_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    have matrix_linear_eq_lem_5150 : Real.exp η ≤ 1 + 2  * η := by
      have habs := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at habs
      linarith [le_abs_self (Real.exp  η - 1)]
    calc Real.exp (((logDef_50 η : ℤ) :  ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.2 hk
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 3 := by linarith
  ·
    have hM : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T := by
      have h1 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 100000 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h1
      exact hR.card_le.trans h1
    have h_le_hyp_8560 : ((convexMeasureDef_68 β r : ℕ) : ℝ) ≤ sc.T := hR.val_fld_5334.trans prop_fld_1586
    have h_le_hyp_15378 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    have h_log_le_hyp_686 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := h_log_le_hyp_12.trans prop_fld_1586
    have h_sum_hyp_8 : core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n ≤ (2 * sc.T ^ 2) ^ 2 := by
      have e : core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n =
          (((convexMeasureDef_68 β r : ℕ) : ℝ) + 1) * ((convexMeasureDef_68 β r : ℕ) : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by
        unfold core_arithmetic_le_lem_5138
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ ((convexMeasureDef_68 β r : ℕ) : ℝ) := Nat.cast_nonneg _
      have hA : (((convexMeasureDef_68 β r : ℕ) : ℝ) + 1) * ((convexMeasureDef_68 β r : ℕ) : ℝ) ^ 2 ≤ (2 * sc.T) * sc.T ^ 2 := by
        have h3 : ((convexMeasureDef_68 β r : ℕ) : ℝ) + 1 ≤ 2 * sc.T := by linarith
        have h4 : ((convexMeasureDef_68 β r : ℕ) : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h0 h_le_hyp_8560 2
        exact mul_le_mul h3 h4 (by positivity) (by linarith)
      rw [e]
      calc _ ≤ (2 * sc.T) * sc.T ^ 2 * sc.T := mul_le_mul hA h_log_le_hyp_686 h_le_hyp_15378 (by positivity)
        _ = 2 * sc.T ^ 4 := by ring
        _ ≤ 4 * sc.T ^ 4 := by linarith [pow_pos h_lt_hyp_1728 4]
        _ = (2 * sc.T ^ 2) ^ 2 := by ring
    have hs : Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤ 2 * sc.T ^ 2 := by
      calc Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤ Real.sqrt ((2 * sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt h_sum_hyp_8
        _ = 2 * sc.T ^ 2 := Real.sqrt_sq (by positivity)
    have hM1 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have hLHS : 2 * ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) * Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) ≤
        8 * sc.T ^ 3 := by
      calc 2 * ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) + 1) * Real.sqrt (core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n)
          ≤ 2 * (2 * sc.T) * (2 * sc.T ^ 2) :=
            mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
        _ = 8 * sc.T ^ 3 := by ring
    have h_step_hyp_2420 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h_le_hyp_10326 : (1 : ℝ) ≤ ((convexMeasureDef_276 β r : ℕ) : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hN.prop_fld_2116
      unfold convexMeasureDef_276
      push_cast
      linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]
    have core_arithmetic_eq_lem_23628 : (2 : ℝ) ≤ sc.T ^ 6 := by
      have := pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 6 by norm_num)
      rw [pow_one] at this
      linarith
    have h_le_hyp_2778 : 2 * sc.T ^ 4 ≤ h := by
      calc 2 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 (by positivity)
        _ = sc.T ^ 10 := by ring
        _ ≤ h := h_eq_hyp_1070
    have hmid : 8 * sc.T ^ 3 ≤ sc.T⁻¹ * (4 * h) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h_lt_hyp_1728]
      nlinarith
    have hA : 4 * h ≤ 3 * convexMeasureDef_756 h * ((convexMeasureDef_276 β r : ℕ) : ℝ) := by
      have : h * 1 ≤ h * ((convexMeasureDef_276 β r : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h_le_hyp_10326 h_le_hyp_2020.le
      unfold convexMeasureDef_756
      nlinarith
    have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_nonneg h_lt_hyp_1728.le _
    calc _ ≤ 8 * sc.T ^ 3 := hLHS
      _ ≤ sc.T⁻¹ * (4 * h) := hmid
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 1 * (3 * convexMeasureDef_756 h * ((convexMeasureDef_276 β r : ℕ) : ℝ)) :=
        mul_le_mul h_step_hyp_2420 hA (by linarith) h_step_hyp_51018

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs576
