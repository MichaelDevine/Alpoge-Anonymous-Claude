module
public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open Real

private theorem complex_norm_le_lem_15 {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem complex_norm_le_lem_43 {w : ℂ} (hw : 1 ≤ |w.im|) (n : ℕ) :
    ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have aux_sym_6739 : (w + n).im = w.im := by simp
    have h1 : 1 ≤ ‖w + n‖ := hw.trans (aux_sym_6739 ▸ Complex.abs_im_le_norm (w + n))
    have aux_sym_8036 : w + n ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      norm_num at h1
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ aux_sym_8036, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) h1

private theorem complex_norm_le_lem_128 (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using le_abs_self z.im)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simpa using neg_le_abs z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

private theorem complex_norm_le_lem_111 {s : ℂ} (h0 : 0 ≤ s.re) (h12 : s.re ≤ 12)
    (aux_sym_6739 : 1 ≤ |s.im|) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := by
  have aux_sym_8036 : s.im ≠ 0 := by
    intro h
    rw [h, abs_zero] at aux_sym_6739
    norm_num at aux_sym_6739
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm => aux_sym_8036 (by simp [hm])
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_step_47494 : Complex.sin (π * s) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    apply aux_sym_8036
    have hk' : s = k := by
      apply mul_left_cancel₀ hpi
      rw [hk]
      ring
    simp [hk']
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (π * s) / π := by
    have h1 : Complex.Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
      rw [← hrefl]
      field_simp
    rw [h1]
    field_simp
  have hshift : ‖Complex.Gamma (1 - s)‖ ≤ Real.Gamma 14 := by
    have hw : 1 ≤ |(1 - s).im| := by simpa using aux_sym_6739
    refine (complex_norm_le_lem_43 hw 13).trans ?_
    have aux_sym_8919 : (1 - s + (13 : ℕ)).re = 14 - s.re := by
      simp
      ring
    refine (complex_norm_le_lem_15 (by rw [aux_sym_8919]; linarith)).trans ?_
    rw [aux_sym_8919]
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; norm_num)
      (by linarith)
  have h_step_30866 : ‖Complex.sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
    refine (complex_norm_le_lem_128 _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  have h_step_31608 : 0 ≤ Real.Gamma 14 := (Real.Gamma_pos_of_pos (by norm_num)).le
  calc ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖
      ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := mul_le_mul hshift h_step_30866 (norm_nonneg _) h_step_31608
    _ ≤ Real.Gamma 14 * Real.exp (π * |s.im|) * π := by
      have := Real.pi_gt_three
      have : 0 ≤ Real.Gamma 14 * Real.exp (π * |s.im|) := mul_nonneg h_step_31608 (Real.exp_pos _).le
      nlinarith

private theorem complex_norm_le_lem_27 :
    ∃ B : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → |s.im| ≤ 1 → ‖(Complex.Gamma s)⁻¹‖ ≤ B := by
  set S : Set ℂ := {s | 0 ≤ s.re} ∩ {s | s.re ≤ 12} ∩ {s | |s.im| ≤ 1} with hS
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 13)).subset fun s hs => ?_
    obtain ⟨⟨h0, h12⟩, h1⟩ := hs
    simp only [Set.mem_ofPred_eq] at h0 h12 h1
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_nonneg h0]
    linarith
  obtain ⟨B, hB⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hclosed hbdd).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  exact ⟨B, fun s h0 h12 h1 => hB s ⟨⟨h0, h12⟩, h1⟩⟩

theorem aux_lem_26950 : complexNormExpDef_16 := by
  obtain ⟨B, hB⟩ := complex_norm_le_lem_27
  set K : ℝ := max (max B (Real.Gamma 14)) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have h_step_30515 : 0 < K := by linarith
  have h_step_51460 : 0 ≤ Real.log K := Real.log_nonneg hK1
  refine ⟨π + Real.log K, fun s h0 h12 => ?_⟩
  have ht := abs_nonneg s.im
  have hpi := Real.pi_pos
  rcases le_or_gt |s.im| 1 with h1 | h1
  · refine (hB s h0 h12 h1).trans ?_
    calc B ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      _ = Real.exp (Real.log K) := (Real.exp_log h_step_30515).symm
      _ ≤ Real.exp ((π + Real.log K) * (1 + |s.im|)) :=
        Real.exp_le_exp.mpr (by nlinarith)
  · refine (complex_norm_le_lem_111 h0 h12 h1.le).trans ?_
    calc Real.Gamma 14 * Real.exp (π * |s.im|) ≤ K * Real.exp (π * |s.im|) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le
      _ = Real.exp (Real.log K + π * |s.im|) := by
          rw [Real.exp_add, Real.exp_log h_step_30515]
      _ ≤ Real.exp ((π + Real.log K) * (1 + |s.im|)) :=
        Real.exp_le_exp.mpr (by nlinarith)

end AuxNs3019
