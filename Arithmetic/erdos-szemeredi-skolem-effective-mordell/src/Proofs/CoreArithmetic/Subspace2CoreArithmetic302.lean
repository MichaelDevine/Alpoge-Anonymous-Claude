module
public import Proofs.CoreArithmetic.Subspace2Poly136

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem core_arithmetic_prop_lem_302 {A : ℕ → ℕ → ℕ → ℕ} (hL : IsWittSubspaceEqPred998 A) (hP : CoreArithmeticStruct506) (hS : PolyNatDegSumStruct)
    (hM : IsPolyNatDegNeZeroPred) (hR : IsPolyNatDegNormEqZeroPred) (hH : FinrankExpNormStruct) (h_step_hyp_9082 : IsPolyExpNatDegNeZeroPred) (hB : AbsStruct104) :
    IsWittSubspaceEqPred806 (coreArithmeticDef_1740 A) := by
  intro k d t F _ _ hd σ α P hP0 IsPolyCoeffNatDegLePred6 β hβ coeff_ne_zero_of_val_lem
  obtain ⟨hM1, h_step_hyp_40776⟩ := hM k P hP0 IsPolyCoeffNatDegLePred6
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with h_step_hyp_22732
  have h_lt_hyp_2154 : 0 < M := by linarith
  obtain ⟨hα0, h_log_height_hyp_10⟩ := hB.1 F 1 ![α]
  set hh := discrLogAbsDef_12 ![α] with h_step_hyp_46598
  have h_step_hyp_26740 : 1 ≤ hh := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (coreArithmeticDef_1740 A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [coreArithmeticDef_1740]; push_cast; ring
  rw [hcast]
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_log_le_hyp_544 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_hyp_26600 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := h_step_hyp_9082 k P hP0 IsPolyCoeffNatDegLePred6 (σ α) β hPa hβ (Ne.symm coeff_ne_zero_of_val_lem)
    refine le_trans ?_ hsep
    apply mul_le_mul _ h_step_hyp_26600 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P IsPolyCoeffNatDegLePred6
  have h_step_hyp_11710 : ∑ j, σ (polyDef_136 k α j) * (mvpolyPolyDef_92 k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have matrixLinearDef_1242 := hL (k + 1) d t F hd σ (polyDef_136 k α) (mvpolyPolyDef_92 k P) h_step_hyp_11710
  rw [← hsum] at matrixLinearDef_1242
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := hR k P IsPolyCoeffNatDegLePred6 (σ α) β hβ
  have h_exp_le_hyp_16 : mvpolyPolyDef_92 k P ≠ 0 := by
    intro h; apply h_step_hyp_11710; simp [h]
  have hs1 : 1 ≤ absDef_380 (mvpolyPolyDef_92 k P) := hB.2 _ _ h_exp_le_hyp_16
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (polyDef_136 k α)
  have deriv_coeff_nat_deg_le_lem_6 := hP F k α
  have h_step_hyp_11700 : discrLogAbsDef_12 (polyDef_136 k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : discrLogAbsDef_12 (polyDef_136 k α) = hh + (formHeight (polyDef_136 k α) - formHeight ![α]) := by
      simp only [h_step_hyp_46598, discrLogAbsDef_12]; ring
    rw [e1]
    have : (k : ℝ) * formHeight ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_758
    nlinarith
  have h_step_hyp_7268 := hH F σ α
  rw [hd] at h_step_hyp_7268
  set CoreArithmeticNs1650 := max 1 ‖σ α‖ with hHs
  have h_le_hyp_15084 : 1 ≤ CoreArithmeticNs1650 := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have h_exp_eq_hyp_8 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have h_step_hyp_4904 : 0 ≤ E := by rw [h_exp_eq_hyp_8]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ absDef_380 (mvpolyPolyDef_92 k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_step_hyp_40776 (by linarith)
  have h_le_hyp_2840 : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow h_le_hyp_2840.le h_lt_hyp_2154.le, Real.rpow_def_of_pos h_le_hyp_2840, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * CoreArithmeticNs1650 ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * CoreArithmeticNs1650 ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * absDef_380 (mvpolyPolyDef_92 k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := matrixLinearDef_1242
      _ ≤ ‖σ α - β‖ * 2 ^ k * CoreArithmeticNs1650 ^ k * M := witt_subspace_prop_of_mvpoly_poly_lem_138
      _ = ‖σ α - β‖ * (2 ^ k * CoreArithmeticNs1650 ^ k * M) := by ring
  have h_le_hyp_6800 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [h_exp_eq_hyp_8]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add h_lt_hyp_2154]; ring_nf
  have h_step_hyp_7586 : CoreArithmeticNs1650 ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h_step_hyp_7268 k
  have h_step_hyp_53500 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log h_le_hyp_2840, Real.log_pow]
  have matrix_linear_eq_lem_5150 : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * CoreArithmeticNs1650 ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight ![α]))) := by
          rw [h_step_hyp_53500]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left h_step_hyp_11700 h_ne_zero_hyp_1368
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [h_exp_eq_hyp_8]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6 core_arithmetic_exists_lem_758
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
            have := mul_le_mul_of_nonneg_left hc core_arithmetic_exists_lem_758
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right core_arithmetic_exists_lem_758 h_log_eq_hyp_6
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) h_step_hyp_26740
          have core_arithmetic_eq_lem_23628 : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * CoreArithmeticNs1650 ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * CoreArithmeticNs1650 ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * CoreArithmeticNs1650 ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [h_le_hyp_6800]; exact mul_le_mul_of_nonneg_right matrix_linear_eq_lem_5150 (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * discrLogAbsDef_12 (polyDef_136 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * CoreArithmeticNs1650 ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end Arithmetic2.Roth.Subspace2
