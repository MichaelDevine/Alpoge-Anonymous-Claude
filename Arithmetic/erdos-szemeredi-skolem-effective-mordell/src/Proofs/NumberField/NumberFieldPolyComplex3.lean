module
public import Proofs.NumberField.NumberFieldPolyFinrank17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_2187 {A : ℕ → ℕ → ℕ → ℕ} (hL : auxDef_8820 A) (hP : numberFieldDef_227) (hS : polyRingHomComplexDef_5)
    (hM : polyComplexDef_19) (hR : polyComplexNormDef_19) (hH : numberFieldFinrankRingHomDef_8) (h_step_7988 : polyComplexNormDef_4) (hB : numberFieldDef_204) :
    auxDef_7042 (auxDef_8256 A) := by
  intro k d t F _ _ hd σ α P hP0 aux_sym_8921 β hβ aux_sym_8036
  obtain ⟨hM1, h_step_36023⟩ := hM k P hP0 aux_sym_8921
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with h_step_20107
  have h_step_52482 : 0 < M := by linarith
  obtain ⟨hα0, h_step_3691⟩ := hB.1 F 1 ![α]
  set hh := logDef_125 ![α] with h_step_41166
  have h_step_23650 : 1 ≤ hh := by linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have h_step_37854 : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (auxDef_8256 A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [auxDef_8256]; push_cast; ring
  rw [hcast]
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h_step_27933 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_23535 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := h_step_7988 k P hP0 aux_sym_8921 (σ α) β hPa hβ (Ne.symm aux_sym_8036)
    refine le_trans ?_ hsep
    apply mul_le_mul _ h_step_23535 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P aux_sym_8921
  have h_step_10306 : ∑ j, σ (auxDef_14154 k α j) * (coeffDef_3 k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have aux_sym_8385 := hL (k + 1) d t F hd σ (auxDef_14154 k α) (coeffDef_3 k P) h_step_10306
  rw [← hsum] at aux_sym_8385
  have aux_sym_5102 := hR k P aux_sym_8921 (σ α) β hβ
  have h_step_8070 : coeffDef_3 k P ≠ 0 := by
    intro h; apply h_step_10306; simp [h]
  have hs1 : 1 ≤ aux_sym_7327 (coeffDef_3 k P) := hB.2 _ _ h_step_8070
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (auxDef_14154 k α)
  have aux_sym_5406 := hP F k α
  have h_step_10293 : logDef_125 (auxDef_14154 k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : logDef_125 (auxDef_14154 k α) = hh + (aux_sym_9179 (auxDef_14154 k α) - aux_sym_9179 ![α]) := by
      simp only [h_step_41166, logDef_125]; ring
    rw [e1]
    have : (k : ℝ) * aux_sym_9179 ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142
    nlinarith
  have h_step_6378 := hH F σ α
  rw [hd] at h_step_6378
  set aux_sym_4240 := max 1 ‖σ α‖ with hHs
  have h_step_54798 : 1 ≤ aux_sym_4240 := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have h_step_19626 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have h_step_4308 : 0 ≤ E := by rw [h_step_19626]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ aux_sym_7327 (coeffDef_3 k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_step_36023 (by linarith)
  have h_step_10441 : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow h_step_10441.le h_step_52482.le, Real.rpow_def_of_pos h_step_10441, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * aux_sym_4240 ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * aux_sym_4240 ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * aux_sym_7327 (coeffDef_3 k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := aux_sym_8385
      _ ≤ ‖σ α - β‖ * 2 ^ k * aux_sym_4240 ^ k * M := aux_sym_5102
      _ = ‖σ α - β‖ * (2 ^ k * aux_sym_4240 ^ k * M) := by ring
  have h_step_24407 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [h_step_19626]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add h_step_52482]; ring_nf
  have h_step_6652 : aux_sym_4240 ^ k ≤ Real.exp ((k : ℝ) * (d * aux_sym_9179 ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h_step_6378 k
  have h_step_47362 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log h_step_10441, Real.log_pow]
  have aux_sym_4200 : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * aux_sym_4240 ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * aux_sym_9179 ![α]))) := by
          rw [h_step_47362]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * aux_sym_9179 ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left h_step_10293 h_step_37854
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [h_step_19626]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left h_step_11388 aux_sym_6142
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * aux_sym_9179 ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * aux_sym_9179 ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
            have := mul_le_mul_of_nonneg_left hc aux_sym_6142
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right aux_sym_6142 h_step_11388
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) h_step_23650
          have aux_sym_10106 : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, aux_sym_10106]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * aux_sym_4240 ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * aux_sym_4240 ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * aux_sym_4240 ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [h_step_24407]; exact mul_le_mul_of_nonneg_right aux_sym_4200 (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * logDef_125 (auxDef_14154 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * aux_sym_4240 ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end aux_sym_5167.AuxNs191.AuxNs380
