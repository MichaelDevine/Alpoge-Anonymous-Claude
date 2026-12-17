module

public import Proofs.Measure.MeasureComplexDerivLe12
public import Proofs.Measure.MeasurableMeasureIntegrableEq27
public import Proofs.Measure.MeasureIntegralComplex25
public import Proofs.Measure.MeasureIntegrableIntegralEq71
public import Proofs.Measure.MeasurePrimeComplexLe

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem aux_lem_24356 (h_step_45126 : aux_sym_9833.AuxNs6334 sh) (hD : Nonempty (AuxNs208 sh)) : AuxNs4586 sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, aux_sym_9197⟩ := log_le_lem_706 h_step_45126 K0
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ := D.integral_norm_le_lem
  refine ⟨120 * |C1| + |aux_sym_2246| + 1, fun σ ξ hξ => ?_⟩
  have h_step_12211 : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with h_step_20419
  have h_step_13140 : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have h_step_31060 : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.complexCardSumDef σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.complexCardSumDef σ ξ h (3 / 5 + t * I) with aux_sym_5952
  have hP := D.integral_complex_lem_6 h_step_45126 σ h_step_12211 hh
  have hP' : HasSum (fun pj : ℕ × ℕ => primeLogFinsetDef_7 sh σ pj * auxDef_13879 ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = complexDef_342 ξ h 1 / Fintype.card G + J := D.integral_card_lem σ h_step_12211 hh
  have h_step_1090 : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : complexDef_342 ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [aux_eq_lem_11098 hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := aux_sym_9197 σ ξ h z.re hξ hh h_step_31060 hP'
  have hl := aux_sym_2752 σ ξ h hξ hh h_step_31060
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_step_12211.le _
  have aux_sym_5417 : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) h_step_12211.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have aux_sym_10106 : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, aux_sym_10106]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [h_step_20419, ← Real.rpow_add h_step_12211]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [h_step_20419, ← Real.rpow_sub h_step_12211]
    norm_num
  have aux_sym_7858 : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have aux_sym_755 : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg h_step_12211.le _
  have h_step_46413 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have aux_sym_8407 : |primeLogFinsetDef_2 sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |primeLogFinsetDef_2 sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            h_step_46413
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have aux_sym_6691 : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |aux_sym_2246| * ξ ^ (9 / 10 : ℝ) := by
    have aux_sym_6595 : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [h_step_1090]
      ring
    have aux_sym_8197 : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have h_step_33036 : |J.re| ≤ |aux_sym_2246| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ aux_sym_2246 * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |aux_sym_2246| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2246) hX) hh.le
        _ = |aux_sym_2246| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |aux_sym_2246| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left aux_sym_7858 (abs_nonneg aux_sym_2246)
    rw [aux_sym_6595]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |aux_sym_2246| * ξ ^ (9 / 10 : ℝ) := add_le_add (aux_sym_8197.trans aux_sym_755) h_step_33036
  calc |primeLogFinsetDef_2 sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |primeLogFinsetDef_2 sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |aux_sym_2246| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add aux_sym_8407 aux_sym_6691
    _ = (120 * |C1| + |aux_sym_2246| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end aux_sym_10207
