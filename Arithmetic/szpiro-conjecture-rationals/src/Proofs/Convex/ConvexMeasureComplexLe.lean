module
public import Proofs.Weierstrass.WeierstrassPrimeComplex2

@[expose] public section

namespace AuxNs3019

open Real

private theorem complex_norm_le_lem_132 (w : ℂ) (n : ℕ) :
    (∏ k ∈ Finset.range n, ‖w + k‖) * ‖Complex.Gamma w‖ ≤ ‖Complex.Gamma (w + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range n, ‖w + k‖) _, mul_assoc]
    by_cases h : w + n = 0
    · rw [h, norm_zero, zero_mul]
      exact norm_nonneg _
    · rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h, norm_mul]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)

private theorem complex_norm_le_lem_15 {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem complex_norm_le_lem_13 (z : ℂ) :
    ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| ∧
      ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
  simp only [Complex.norm_exp]
  exact ⟨Real.exp_le_exp.mpr (by simpa using neg_le_abs z.im),
    Real.exp_le_exp.mpr (by simpa using le_abs_self z.im)⟩

private theorem complex_norm_le_lem_128 (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  obtain ⟨h1, h2⟩ := complex_norm_le_lem_13 z
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

private theorem complex_norm_le_lem_69 (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  obtain ⟨h1, h2⟩ := complex_norm_le_lem_13 z
  rw [Complex.cos, norm_div, Complex.norm_two]
  linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]

private theorem complex_ne_zero_lem_3 {s : ℂ} (h : ∀ k : ℤ, s ≠ k) : Complex.sin (π * s) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  apply h k
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ hpi
  rw [hk]
  ring

private theorem complex_norm_le_lem_133 {s : ℂ} (h_step_47494 : Complex.sin (π * s) ≠ 0) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ / π := by
  by_cases hG : Complex.Gamma s = 0
  · rw [hG, inv_zero, norm_zero]
    have := Real.pi_pos
    positivity
  · have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (π * s) / π := by
      have h1 : Complex.Gamma (1 - s) = π / Complex.sin (π * s) / Complex.Gamma s := by
        rw [← hrefl]
        field_simp
      rw [h1]
      field_simp
    rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem complex_norm_le_of_finset_lem_2 {s : ℂ} (h_step_47494 : Complex.sin (π * s) ≠ 0)
    (hl : -1 / 2 ≤ s.re) (hr : s.re ≤ 25 / 2)
    (aux_sym_8200 : 1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ (Nat.factorial 15 : ℝ) * Real.exp (π * |s.im|) := by
  have hshift : ‖Complex.Gamma (1 - s)‖ ≤ Nat.factorial 15 := by
    have h1 := complex_norm_le_lem_132 (1 - s) 14
    have aux_sym_8919 : (1 - s + ((14 : ℕ) : ℂ)).re = 15 - s.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      norm_num
      ring
    have h2 : ‖Complex.Gamma (1 - s + ((14 : ℕ) : ℂ))‖ ≤ Real.Gamma (15 - s.re) := by
      rw [← aux_sym_8919]
      exact complex_norm_le_lem_15 (by rw [aux_sym_8919]; linarith)
    have h3 : Real.Gamma (15 - s.re) ≤ Real.Gamma 16 :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; norm_num) (by linarith)
    have h4 : Real.Gamma 16 = Nat.factorial 15 := by
      rw [show (16 : ℝ) = ((15 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have h5 : ‖Complex.Gamma (1 - s)‖ ≤
        (∏ k ∈ Finset.range 14, ‖1 - s + k‖) * ‖Complex.Gamma (1 - s)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) aux_sym_8200
    linarith
  have h_step_30866 : ‖Complex.sin (π * s)‖ ≤ Real.exp (π * |s.im|) := by
    refine (complex_norm_le_lem_128 _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hfac : (0 : ℝ) ≤ Nat.factorial 15 := by positivity
  calc ‖(Complex.Gamma s)⁻¹‖ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ / π :=
        complex_norm_le_lem_133 h_step_47494
    _ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ :=
        div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ ≤ (Nat.factorial 15 : ℝ) * Real.exp (π * |s.im|) :=
        mul_le_mul hshift h_step_30866 (norm_nonneg _) hfac

private theorem exp_le_lem_199 {x : ℝ} (hx : x ≤ 2.7182818283 ^ 31) : x ≤ Real.exp 31 := by
  rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  exact hx.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 31)

private theorem exp_le_lem_105 {x : ℝ} (hx : 0 ≤ x) :
    (Nat.factorial 15 : ℝ) * Real.exp (π * x) ≤ Real.exp (31 + 4 * x) := by
  have h31 : (Nat.factorial 15 : ℝ) ≤ Real.exp 31 :=
    exp_le_lem_199 (by norm_num [Nat.factorial])
  have h4 : Real.exp (π * x) ≤ Real.exp (4 * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right Real.pi_le_four hx)
  rw [Real.exp_add]
  exact mul_le_mul h31 h4 (Real.exp_pos _).le (Real.exp_pos _).le

private theorem norm_finset_le_of_complex_lem_4 {s : ℂ} (h : ∀ k : ℕ, 1 ≤ ‖1 - s + k‖) :
    1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
  calc (1 : ℝ) = ∏ _k ∈ Finset.range 14, (1 : ℝ) := by simp
    _ ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun k _ => h k)

private theorem complex_norm_le_lem_10 {z : ℂ} (hz : |z.im| ≤ 1) (n : ℕ) :
    ‖Complex.sin (π * z)‖ ≤ π * Real.exp π * ‖z - n‖ := by
  set S : Set ℂ := {c : ℂ | -1 ≤ c.im} ∩ {c : ℂ | c.im ≤ 1} with hS
  have hconv : Convex ℝ S := (convex_halfSpace_im_ge (-1)).inter (convex_halfSpace_im_le 1)
  have hd : ∀ x : ℂ, HasDerivAt (fun w : ℂ => Complex.sin (π * w)) (Complex.cos (π * x) * π) x := by
    intro x
    have := ((hasDerivAt_id x).const_mul (π : ℂ)).csin
    simpa using this
  have hbound : ∀ x ∈ S, ‖deriv (fun w : ℂ => Complex.sin (π * w)) x‖ ≤ π * Real.exp π := by
    intro x hx
    rw [(hd x).deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      mul_comm]
    refine mul_le_mul_of_nonneg_left ((complex_norm_le_lem_69 _).trans
      (Real.exp_le_exp.mpr ?_)) Real.pi_pos.le
    have aux_sym_6739 : ((π : ℂ) * x).im = π * x.im := by simp
    have hx1 : |x.im| ≤ 1 := abs_le.mpr ⟨hx.1, hx.2⟩
    rw [aux_sym_6739, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hn : (n : ℂ) ∈ S := ⟨by simp, by simp⟩
  have h_step_3067 : z ∈ S := ⟨(abs_le.mp hz).1, (abs_le.mp hz).2⟩
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (fun x _ => (hd x).differentiableAt)
    hbound hn h_step_3067
  have h0 : Complex.sin (π * n) = 0 := by rw [mul_comm]; exact Complex.sin_nat_mul_pi n
  simpa only [h0, sub_zero] using h

private theorem aux_le_lem_7522 {σ : ℝ} (h0 : 0 ≤ σ) (h12 : σ ≤ 12) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 13 ∧ ∀ k : ℕ, k + 1 ≠ n → 1 / 2 ≤ |(k : ℝ) + 1 - σ| := by
  set m := ⌊σ + 1 / 2⌋₊ with hm
  have h_step_7483 : (m : ℝ) ≤ σ + 1 / 2 := Nat.floor_le (by linarith)
  have h_step_10845 : σ + 1 / 2 < m + 1 := Nat.lt_floor_add_one _
  have h_step_26068 : m ≤ 12 := by
    have : (m : ℝ) < 13 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · refine ⟨1, le_rfl, by norm_num, fun k hk => ?_⟩
    have aux_sym_6640 : 1 ≤ k := by omega
    have h_step_12079 : (1 : ℝ) ≤ k := by exact_mod_cast aux_sym_6640
    rw [hm0] at h_step_10845
    push_cast at h_step_10845
    rw [abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨m, hm0, by omega, fun k hk => ?_⟩
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · have : (k : ℝ) + 1 + 1 ≤ m := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (m : ℝ) + 1 ≤ k + 1 := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith

private theorem complex_norm_le_lem_63 {s : ℂ} {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 13)
    (h_step_54295 : ∀ k : ℕ, k + 1 ≠ n → 1 / 2 ≤ |(k : ℝ) + 1 - s.re|) :
    ‖(n : ℂ) - s‖ / 2 ^ 12 ≤ ∏ k ∈ Finset.range 13, ‖1 - s + k‖ := by
  have hmem : n - 1 ∈ Finset.range 13 := Finset.mem_range.mpr (by omega)
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hfac : ‖1 - s + ((n - 1 : ℕ) : ℂ)‖ = ‖(n : ℂ) - s‖ := by
    congr 1
    rw [Nat.cast_sub hn1]
    ring
  have h_step_12352 : (1 / 2 : ℝ) ^ 12 ≤ ∏ k ∈ (Finset.range 13).erase (n - 1), ‖1 - s + k‖ := by
    calc (1 / 2 : ℝ) ^ 12 = ∏ _k ∈ (Finset.range 13).erase (n - 1), (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hmem, Finset.card_range]
      _ ≤ ∏ k ∈ (Finset.range 13).erase (n - 1), ‖1 - s + k‖ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun k hk => ?_)
          have aux_sym_11025 : k + 1 ≠ n := by
            have := Finset.ne_of_mem_erase hk
            omega
          refine (h_step_54295 k aux_sym_11025).trans (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _))
          simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
          congr 1
          ring
  rw [hfac]
  have h0 := norm_nonneg ((n : ℂ) - s)
  calc ‖(n : ℂ) - s‖ / 2 ^ 12 = ‖(n : ℂ) - s‖ * (1 / 2) ^ 12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h_step_12352 h0

private theorem complex_norm_le_lem_77 (m : ℕ) : ‖(Complex.Gamma m)⁻¹‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Complex.Gamma_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.cast_succ, Complex.Gamma_nat_eq_factorial, norm_inv]
    have : (1 : ℝ) ≤ ‖((k.factorial : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact_mod_cast k.factorial_pos
    exact inv_le_one_of_one_le₀ this

private theorem exp_le_lem_227 :
    (2 : ℝ) ^ 12 * (Nat.factorial 13 : ℝ) * Real.exp π ≤ Real.exp 35 := by
  have h31 : (2 : ℝ) ^ 12 * (Nat.factorial 13 : ℝ) ≤ Real.exp 31 :=
    exp_le_lem_199 (by norm_num [Nat.factorial])
  have h4 : Real.exp π ≤ Real.exp 4 := Real.exp_le_exp.mpr Real.pi_le_four
  calc (2 : ℝ) ^ 12 * (Nat.factorial 13 : ℝ) * Real.exp π ≤ Real.exp 31 * Real.exp 4 :=
        mul_le_mul h31 h4 (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp 35 := by rw [← Real.exp_add]; norm_num

private theorem complex_norm_le_lem_165 {s : ℂ} (h0 : 0 ≤ s.re) (h12 : s.re ≤ 12)
    (h1 : |s.im| ≤ 1) : ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp 35 := by
  by_cases h_step_47494 : Complex.sin (π * s) = 0
  · obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h_step_47494
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : s = k := by
      apply mul_left_cancel₀ hpi
      rw [hk]
      ring
    have aux_sym_6142 : 0 ≤ k := by
      have := congrArg Complex.re hs
      simp only [Complex.intCast_re] at this
      have : (0 : ℝ) ≤ k := this ▸ h0
      exact_mod_cast this
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le aux_sym_6142
    rw [hs, Int.cast_natCast]
    exact (complex_norm_le_lem_77 m).trans (Real.one_le_exp (by norm_num))
  obtain ⟨n, hn1, h_step_23936, h_step_54295⟩ := aux_le_lem_7522 h0 h12
  have aux_sym_8200 := complex_norm_le_lem_63 hn1 h_step_23936 h_step_54295
  have hshift : ‖Complex.Gamma (1 - s)‖ * (‖(n : ℂ) - s‖ / 2 ^ 12) ≤ Nat.factorial 13 := by
    have h_step_48525 := complex_norm_le_lem_132 (1 - s) 13
    have aux_sym_8919 : (1 - s + ((13 : ℕ) : ℂ)).re = 14 - s.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.natCast_re]
      norm_num
      ring
    have h2 : ‖Complex.Gamma (1 - s + ((13 : ℕ) : ℂ))‖ ≤ Real.Gamma (14 - s.re) := by
      rw [← aux_sym_8919]
      exact complex_norm_le_lem_15 (by rw [aux_sym_8919]; linarith)
    have h3 : Real.Gamma (14 - s.re) ≤ Real.Gamma 14 :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp only [Set.mem_Ici]; linarith)
        (by simp only [Set.mem_Ici]; norm_num) (by linarith)
    have h4 : Real.Gamma 14 = Nat.factorial 13 := by
      rw [show (14 : ℝ) = ((13 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have h5 : ‖Complex.Gamma (1 - s)‖ * (‖(n : ℂ) - s‖ / 2 ^ 12) ≤
        ‖Complex.Gamma (1 - s)‖ * ∏ k ∈ Finset.range 13, ‖1 - s + k‖ :=
      mul_le_mul_of_nonneg_left aux_sym_8200 (norm_nonneg _)
    exact h5.trans ((mul_comm _ _).le.trans (h_step_48525.trans (h2.trans (h3.trans h4.le))))
  have h_step_30866 := complex_norm_le_lem_10 h1 n
  rw [norm_sub_rev] at h_step_30866
  have hG := norm_nonneg (Complex.Gamma (1 - s))
  have hpi := Real.pi_pos
  calc ‖(Complex.Gamma s)⁻¹‖ ≤ ‖Complex.Gamma (1 - s)‖ * ‖Complex.sin (π * s)‖ / π :=
        complex_norm_le_lem_133 h_step_47494
    _ ≤ ‖Complex.Gamma (1 - s)‖ * (π * Real.exp π * ‖(n : ℂ) - s‖) / π := by gcongr
    _ = 2 ^ 12 * (‖Complex.Gamma (1 - s)‖ * (‖(n : ℂ) - s‖ / 2 ^ 12)) * Real.exp π := by
        field_simp
    _ ≤ 2 ^ 12 * (Nat.factorial 13 : ℝ) * Real.exp π := by gcongr
    _ ≤ Real.exp 35 := exp_le_lem_227

theorem aux_lem_10714 : auxDef_2095 := by
  unfold auxDef_2095 complexNormExpDef_5 auxDef_12475
  intro s h0 h12
  push_cast
  have ht := abs_nonneg s.im
  rcases le_or_gt |s.im| 1 with h1 | h1
  · exact (complex_norm_le_lem_165 h0 h12 h1).trans (Real.exp_le_exp.mpr (by nlinarith))
  · have h_step_47494 : Complex.sin (π * s) ≠ 0 := by
      refine complex_ne_zero_lem_3 fun k hk => ?_
      have := congrArg Complex.im hk
      simp only [Complex.intCast_im] at this
      rw [this, abs_zero] at h1
      norm_num at h1
    have aux_sym_8200 : 1 ≤ ∏ k ∈ Finset.range 14, ‖1 - s + k‖ := by
      refine norm_finset_le_of_complex_lem_4 fun k =>
        h1.le.trans (le_of_eq_of_le ?_ (Complex.abs_im_le_norm _))
      simp
    refine (complex_norm_le_of_finset_lem_2 h_step_47494 (by linarith) (by linarith) aux_sym_8200).trans ?_
    refine (exp_le_lem_105 ht).trans (Real.exp_le_exp.mpr ?_)
    nlinarith

end AuxNs3019
