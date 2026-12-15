module
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

@[expose] public section

namespace Corollaries

open UpperHalfPlane CongruenceSubgroup Real MeasureTheory
open scoped MatrixGroups ModularForm

private lemma convex_measure_eq_lem_1734 {t : ℝ} (ht : 0 < t) :
    ((ofComplex (Complex.I * t) : ℍ) : ℂ) = Complex.I * t := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]

private lemma convex_measure_eq_lem_7044 {t : ℝ} (ht : 0 < t) :
    ((ofComplex (Complex.I * t) : ℍ) : ℂ).im = t := by
  rw [convex_measure_eq_lem_1734 ht]; simp

private lemma abs_le_lem_754 {a : ℕ → ℤ} (ha : IsCardAbsLePred a) (n : ℕ) :
    |(a n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  refine (ha n).trans ?_
  have h1 : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have h2 : √(n : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  calc (n.divisors.card : ℝ) * √n ≤ n * n := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = (n : ℝ) ^ 2 := by ring

private lemma convex_measure_prop_of_norm_sum_lem {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : CoreArithmeticNs2810 f a)
    (ha : IsCardAbsLePred a) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ‖f (ofComplex (Complex.I * t))‖ ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨(Gamma0 M : Subgroup (GL (Fin 2) ℝ)).isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hs := ModularForm.hasSum_qExpansion f one_pos hΓ (ofComplex (Complex.I * t))
  have hr : ‖exp (-π)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (by linarith [pi_pos])
  have hg := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).hasSum
  refine hs.norm_le_of_bounded hg fun n => ?_
  rw [hf n, norm_mul, norm_pow, Function.Periodic.norm_qParam, convex_measure_eq_lem_7044 (by linarith)]
  have hq : exp (-2 * π * t / 1) ≤ exp (-π) := exp_le_exp.mpr (by nlinarith [pi_pos])
  have ha' : ‖(a n : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
    rw [Complex.norm_intCast]; exact abs_le_lem_754 ha n
  exact mul_le_mul ha' (pow_le_pow_left₀ (exp_pos _).le hq n) (by positivity) (by positivity)

private lemma norm_dvd_lem_2 (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(F ∣[(2 : ℤ)] ModularGroup.S) (ofComplex (Complex.I * (t⁻¹ : ℝ)))‖ =
      t ^ 2 * ‖F (ofComplex (Complex.I * t))‖ := by
  have hτ := convex_measure_eq_lem_1734 (inv_pos.mpr ht)
  have hS : ModularGroup.S • ofComplex (Complex.I * (t⁻¹ : ℝ)) = ofComplex (Complex.I * t) := by
    ext1
    rw [modular_S_smul, UpperHalfPlane.coe_mk, hτ, convex_measure_eq_lem_1734 ht]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [ModularForm.SL_slash_apply, hS, norm_mul, norm_zpow]
  have hd : ‖denom ModularGroup.S (ofComplex (Complex.I * (t⁻¹ : ℝ)))‖ = t⁻¹ := by
    rw [ModularGroup.denom_S, hτ, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht), one_mul]
  rw [hd]
  have : t⁻¹ ^ (-(2 : ℤ)) = t ^ 2 := by
    rw [zpow_neg, inv_zpow', zpow_neg, inv_inv]; norm_cast
  rw [this, mul_comm]

private lemma convex_measure_le_lem_2862 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * exp (-x) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp x hx n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h
  calc x ^ n * exp (-x) ≤ exp x * n.factorial * exp (-x) := by gcongr
    _ = n.factorial := by rw [mul_comm (exp x), mul_assoc, ← Real.exp_add]; simp

private lemma convex_measure_le_lem_1246 {σ t : ℝ} (h12 : σ ≤ 12) (ht : 1 ≤ t) :
    t ^ (σ - 1) ≤ t ^ 11 := by
  calc t ^ (σ - 1) ≤ t ^ ((11 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)
    _ = t ^ 11 := Real.rpow_natCast t 11

private lemma convex_measure_le_lem_2536 {σ t : ℝ} (h0 : 0 ≤ σ) (matrix_linear_exists_lem_1318 : 0 < t) (ht : t ≤ 1) :
    t ^ (σ - 1) ≤ t⁻¹ := by
  calc t ^ (σ - 1) ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge matrix_linear_exists_lem_1318 ht (by linarith)
    _ = t⁻¹ := Real.rpow_neg_one t

private noncomputable def IsNormAbsLePred12 (C B : ℝ) : ℝ :=
  2 * (Nat.factorial 13 : ℝ) * |C| + 10240 * |B| + 12 * |C|

private lemma norm_le_lem_308 {C B : ℝ} {M : ℕ} (hM : 1 ≤ M) (F : ℍ → ℂ)
    (hax : ∀ (γ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖(F ∣[(2 : ℤ)] γ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M))
    (matrix_linear_eq_lem_10524 : ∀ t : ℝ, 1 / 2 ≤ t → ‖F (ofComplex (Complex.I * t))‖ ≤ B)
    {σ t : ℝ} (h0 : 0 ≤ σ) (h12 : σ ≤ 12) (ht : 0 < t) :
    t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2) ≤
      IsNormAbsLePred12 C B * (M : ℝ) ^ 16 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hg0 : 0 ≤ ‖F (ofComplex (Complex.I * t))‖ := norm_nonneg _
  have hrp : 0 ≤ t ^ (σ - 1) := Real.rpow_nonneg ht.le _
  have hC := abs_nonneg C
  have hB := abs_nonneg B
  have h_le_hyp_7800 : ∀ k ≤ 16, (M : ℝ) ^ k ≤ (M : ℝ) ^ 16 := fun k hk => pow_le_pow_right₀ hM1 hk
  unfold IsNormAbsLePred12
  rcases le_or_gt 2 t with h2 | h2
  · have core_arithmetic_eq_of_has_deriv_lem : (ofComplex (Complex.I * t)).im = t := convex_measure_eq_lem_7044 ht
    have hb := hax 1 _ (core_arithmetic_eq_of_has_deriv_lem ▸ h2)
    rw [SlashAction.slash_one, core_arithmetic_eq_of_has_deriv_lem] at hb
    have hb' : ‖F (ofComplex (Complex.I * t))‖ ≤ |C| * (M : ℝ) ^ 3 * exp (-t / M) :=
      hb.trans (by gcongr; exact le_abs_self C)
    have hr := convex_measure_le_lem_1246 h12 (by linarith : (1 : ℝ) ≤ t)
    have hx := convex_measure_le_lem_2862 (div_nonneg ht.le hMp.le : 0 ≤ t / M) 13
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ t ^ 11 * (|C| * (M : ℝ) ^ 3 * exp (-t / M)) * (2 * t ^ 2) := by
          gcongr; nlinarith
      _ = 2 * |C| * (M : ℝ) ^ 16 * ((t / M) ^ 13 * exp (-(t / M))) := by
          rw [neg_div]; field_simp
      _ ≤ 2 * |C| * (M : ℝ) ^ 16 * (Nat.factorial 13 : ℝ) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (10240 * |B| + 12 * |C|) * (M : ℝ) ^ 16 := by positivity
          nlinarith
  rcases le_or_gt t (1 / 2) with h3 | h3
  · have hti : 0 < t⁻¹ := inv_pos.mpr ht
    have core_arithmetic_eq_of_has_deriv_lem : (ofComplex (Complex.I * (t⁻¹ : ℝ))).im = t⁻¹ := convex_measure_eq_lem_7044 hti
    have h2' : 2 ≤ t⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) ht]; linarith
    have hb := hax ModularGroup.S _ (core_arithmetic_eq_of_has_deriv_lem ▸ h2')
    rw [norm_dvd_lem_2 F ht, core_arithmetic_eq_of_has_deriv_lem] at hb
    have hr := convex_measure_le_lem_2536 h0 ht (by linarith)
    have hx := convex_measure_le_lem_2862 (div_nonneg hti.le hMp.le : 0 ≤ t⁻¹ / M) 3
    have core_arithmetic_eq_lem_23628 := h_le_hyp_7800 6 (by norm_num)
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ t⁻¹ * ‖F (ofComplex (Complex.I * t))‖ * 2 := by gcongr; nlinarith
      _ = 2 * t⁻¹ ^ 3 * (t ^ 2 * ‖F (ofComplex (Complex.I * t))‖) := by
          field_simp
      _ ≤ 2 * t⁻¹ ^ 3 * (|C| * (M : ℝ) ^ 3 * exp (-t⁻¹ / M)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          gcongr; exact le_abs_self C
      _ = 2 * |C| * (M : ℝ) ^ 6 * ((t⁻¹ / M) ^ 3 * exp (-(t⁻¹ / M))) := by
          rw [neg_div]; field_simp
      _ ≤ 2 * |C| * (M : ℝ) ^ 6 * (Nat.factorial 3 : ℝ) := by gcongr
      _ ≤ _ := by
          have e : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          have : 0 ≤ (2 * (Nat.factorial 13 : ℝ) * |C| + 10240 * |B|) * (M : ℝ) ^ 16 := by
            positivity
          rw [e]; nlinarith
  · have hb := matrix_linear_eq_lem_10524 t h3.le
    have hr : t ^ (σ - 1) ≤ 2 ^ 11 := by
      rcases le_or_gt 1 t with h1 | h1
      · exact (convex_measure_le_lem_1246 h12 h1).trans (by gcongr)
      · refine (convex_measure_le_lem_2536 h0 ht h1.le).trans ?_
        rw [inv_le_comm₀ ht (by norm_num)]; linarith
    calc t ^ (σ - 1) * ‖F (ofComplex (Complex.I * t))‖ * (1 + t ^ 2)
        ≤ 2 ^ 11 * |B| * 5 := by
          gcongr
          · exact hb.trans (le_abs_self B)
          · nlinarith
      _ ≤ _ := by
          have : 0 ≤ (2 * (Nat.factorial 13 : ℝ) * |C| + 12 * |C|) * (M : ℝ) ^ 16 := by
            positivity
          have : |B| ≤ |B| * (M : ℝ) ^ 16 := le_mul_of_one_le_right hB (one_le_pow₀ hM1)
          nlinarith

private lemma norm_le_lem_686 {K : ℝ} (hK0 : 0 ≤ K) (g : ℝ → ℂ) (s : ℂ)
    (hK : ∀ t : ℝ, 0 < t → t ^ (s.re - 1) * ‖g t‖ * (1 + t ^ 2) ≤ K) :
    ‖mellin g s‖ ≤ K * π := by
  unfold mellin
  have hint : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul K
  calc ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • g t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), K * (1 + t ^ 2)⁻¹ := by
        refine norm_integral_le_of_norm_le hint.integrableOn ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
          le_mul_inv_iff₀ (by positivity)]
        exact hK t ht
    _ ≤ ∫ t, K * (1 + t ^ 2)⁻¹ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => by positivity)
    _ = K * π := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem convex_measure_eq_lem_7496 : IsMatrixLinearEqPred1762 := by
  intro h_eq_hyp_5844 hax val_fld_1074
  obtain ⟨C, hC⟩ := hax
  obtain ⟨C₀, hC₀⟩ := val_fld_1074
  have hK : 0 ≤ IsNormAbsLePred12 C (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) := by
    unfold IsNormAbsLePred12; positivity
  set K := IsNormAbsLePred12 C (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n)
  set A := (2 * π) ^ (12 : ℝ) * K * π with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
  refine ⟨max C₀ 0 + A + 16, fun M f a G hM hf ha hG s hs0 h_step_hyp_28532 => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ log M := Real.log_nonneg hM1
  obtain ⟨-, h_le_hyp_6126⟩ := (h_eq_hyp_5844 M f a hM hf).2 G hG s
  rw [h_le_hyp_6126, div_eq_mul_inv, norm_mul, norm_mul]
  have hm : ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖ ≤ K * (M : ℝ) ^ 16 * π :=
    norm_le_lem_686 (by positivity) _ s fun t ht =>
      norm_le_lem_308 hM f (hC M f a hM hf ha) (fun t ht => convex_measure_prop_of_norm_sum_lem f a hf ha ht)
        hs0 h_step_hyp_28532 ht
  have h2π : ‖(2 * π : ℂ) ^ s‖ ≤ (2 * π) ^ (12 : ℝ) := by
    have e : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) h_step_hyp_28532
  have hΓ : ‖(Complex.Gamma s)⁻¹‖ ≤ exp (max C₀ 0 * (1 + |s.im|)) :=
    (hC₀ s hs0 h_step_hyp_28532).trans (exp_le_exp.mpr (by gcongr; exact le_max_left _ _))
  have h_exp_hyp_50 : (M : ℝ) ^ 16 = exp (16 * log M) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hMp]
  have h_step_hyp_12108 : A ≤ exp A := by linarith [Real.add_one_le_exp A]
  have h_le_hyp_11678 : 0 ≤ max C₀ 0 := le_max_right _ _
  calc ‖(2 * π : ℂ) ^ s‖ * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ (2 * π) ^ (12 : ℝ) * exp (max C₀ 0 * (1 + |s.im|)) * (K * (M : ℝ) ^ 16 * π) := by
        gcongr
    _ = A * exp (max C₀ 0 * (1 + |s.im|)) * exp (16 * log M) := by rw [hA, ← h_exp_hyp_50]; ring
    _ ≤ exp A * exp (max C₀ 0 * (1 + |s.im|)) * exp (16 * log M) := by gcongr
    _ = exp (A + max C₀ 0 * (1 + |s.im|) + 16 * log M) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ exp ((max C₀ 0 + A + 16) * (1 + |s.im| + log M)) := by
        apply exp_le_exp.mpr
        have := abs_nonneg s.im
        nlinarith [mul_nonneg h_ne_zero_hyp_1368 this, mul_nonneg h_ne_zero_hyp_1368 diff_on_diff_exists_lem_8, mul_nonneg h_le_hyp_11678 diff_on_diff_exists_lem_8]

end Corollaries
