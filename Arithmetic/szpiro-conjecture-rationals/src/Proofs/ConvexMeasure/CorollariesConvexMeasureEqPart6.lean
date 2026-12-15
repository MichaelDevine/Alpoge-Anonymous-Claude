module
public import Proofs.AbelianHeights.CorollariesSizeRoot
import Proofs.ConvexMeasure.CorollariesConvexMeasureDvd
import Proofs.ConvexMeasure.CorollariesNormProdLePart2
import Proofs.ConvexMeasure.CorollariesSubmoduleEq374
import Proofs.ConvexMeasure.CorollariesConvexMeasureEqPart4
import Proofs.ConvexMeasure.CorollariesConvexMeasureLePart6
import Proofs.ZetaLSeries.CorollariesLseriesLt2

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
    have core_arithmetic_eq_lem_23628 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 16 := pow_le_pow_right₀ hM1 (by norm_num)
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

private lemma abs_le_lem_1048 (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk : k < 3 ^ k := Nat.lt_pow_self (by norm_num : 1 < 3)
    have e : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [e, pow_succ 3 k]
    linarith

private lemma convex_measure_le_of_sum_lem_4 : ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n ≤ 2 := by
  have hr0 : 0 ≤ exp (-π) := (exp_pos _).le
  have h_le_hyp_4238 : 6 ≤ exp π := by
    have h1 := Real.add_one_le_exp (π / 2)
    have h2 : exp π = exp (π / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    rw [h2]
    nlinarith [pi_gt_three]
  have hr : exp (-π) ≤ 1 / 6 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num; exact h_le_hyp_4238
  have h_le_hyp_13860 : 0 ≤ 3 * exp (-π) := by positivity
  have h_step_hyp_37372 : 3 * exp (-π) < 1 := by linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ 2 * exp (-π) ^ n) := by
    have hn : ‖exp (-π)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; linarith
    exact summable_pow_mul_geometric_of_norm_lt_one 2 hn
  calc ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n ≤ ∑' n : ℕ, (3 * exp (-π)) ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum (summable_geometric_of_lt_one h_le_hyp_13860 h_step_hyp_37372)
        rw [mul_pow]
        have : ((n : ℝ)) ^ 2 ≤ 3 ^ n := by exact_mod_cast abs_le_lem_1048 n
        exact mul_le_mul_of_nonneg_right this (pow_nonneg hr0 n)
    _ = (1 - 3 * exp (-π))⁻¹ := tsum_geometric_of_lt_one h_le_hyp_13860 h_step_hyp_37372
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith

private def IsConvexMeasureLePred130 (n : ℕ) : ℕ := 10 * (4 * (n + 1)) ^ 4

private lemma convex_measure_le_lem_134 {M k : ℝ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    (1 + log M) ^ 4 ≤ (4 * k) ^ 4 * M ^ (1 / k) := by
  have hl : 0 ≤ log M := Real.log_nonneg hM
  have core_arithmetic_exists_lem_758 : 0 < k := by linarith
  set y := log M / (4 * k) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : 1 + log M ≤ 4 * k * exp y := by
    have he := Real.add_one_le_exp y
    have h_step_hyp_21018 : log M = 4 * k * y := by rw [hy]; field_simp
    rw [h_step_hyp_21018]
    nlinarith
  have h2 : (1 + log M) ^ 4 ≤ (4 * k * exp y) ^ 4 :=
    pow_le_pow_left₀ (by linarith) h1 4
  have h3 : (4 * k * exp y) ^ 4 = (4 * k) ^ 4 * M ^ (1 / k) := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by linarith)]
    congr 2
    rw [hy]
    push_cast
    field_simp
  linarith

private lemma convex_measure_prop_lem_38 (h : IsAbelianHeightsLePred14) :
    IsAbelianHeightsLePred104 IsConvexMeasureLePred130 := by
  intro n M f a hM hf ha
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hk : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  have hb := h M f a hM hf ha
  have hp := convex_measure_le_lem_134 hM1 hk
  have e : (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) = M * M ^ (1 / ((n : ℝ) + 1)) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [e]
  unfold IsConvexMeasureLePred130
  push_cast
  calc normSumIntegralDef f ≤ 10 * M * (1 + log M) ^ 4 := hb
    _ ≤ 10 * M * ((4 * ((n : ℝ) + 1)) ^ 4 * M ^ (1 / ((n : ℝ) + 1))) := by gcongr
    _ = 10 * (4 * ((n : ℝ) + 1)) ^ 4 * (M * M ^ (1 / ((n : ℝ) + 1))) := by ring

private lemma sum_le_lem_874 : abelianHeightsDef_352 IsConvexMeasureLePred130 = 266244 := by
  decide

private lemma sum_le_lem_846 :
    (2 * π) ^ (12 : ℝ) *
        IsNormAbsLePred12 (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) * π ≤ exp 65 := by
  have hB0 : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n := tsum_nonneg fun n => by positivity
  have val_fld_2436 := convex_measure_le_of_sum_lem_4
  have hK0 : 0 ≤ IsNormAbsLePred12 (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) := by
    unfold IsNormAbsLePred12; positivity
  have hK : IsNormAbsLePred12 (266244 : ℕ) (∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n) ≤
      3400000000000000 := by
    unfold IsNormAbsLePred12
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((266244 : ℕ) : ℝ)), abs_of_nonneg hB0]
    have e : (Nat.factorial 13 : ℝ) = 6227020800 := by norm_num [Nat.factorial]
    rw [e]
    push_cast
    linarith
  have h2π : (2 * π) ^ (12 : ℝ) ≤ 4000000000 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (2 * π) ^ 12 ≤ (6.3 : ℝ) ^ 12 :=
          pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 12
      _ ≤ 4000000000 := by norm_num
  have h_step_hyp_5170 : (10 : ℝ) ^ 27 ≤ exp 65 := by
    have he := Real.exp_one_gt_d9
    have deriv_coeff_nat_deg_le_lem_6 : exp 65 = exp 1 ^ 65 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [deriv_coeff_nat_deg_le_lem_6]
    calc (10 : ℝ) ^ 27 ≤ 2.7 ^ 65 := by norm_num
      _ ≤ exp 1 ^ 65 := pow_le_pow_left₀ (by norm_num) (by linarith) 65
  have h1 := mul_le_mul h2π hK hK0 (by norm_num)
  have h2 := mul_le_mul h1 pi_lt_d2.le pi_pos.le (by positivity)
  refine h2.trans ?_
  norm_num at h_step_hyp_5170 ⊢
  linarith

theorem convex_measure_eq_lem_4224 (hP : IsAbelianHeightsLePred14) : IsNormAbsLePred10 := by
  intro M f a G hM hf ha hG s hs0 h_step_hyp_28532
  have hax : IsNormLePred36 266244 := by
    have h := convex_measure_eq_lem_2848 IsConvexMeasureLePred130 convex_measure_eq_lem_2776
      (convex_measure_lt_lem_378 convex_measure_eq_lem_2776 convex_measure_eq_lem_6964) convex_measure_eq_lem_6964
      (convex_measure_prop_lem_38 hP)
    rwa [sum_le_lem_874] at h
  set B := ∑' n : ℕ, (n : ℝ) ^ 2 * exp (-π) ^ n with hB
  have hK : 0 ≤ IsNormAbsLePred12 (266244 : ℕ) B := by unfold IsNormAbsLePred12; positivity
  set K := IsNormAbsLePred12 (266244 : ℕ) B with h_step_hyp_26958
  set A := (2 * π) ^ (12 : ℝ) * K * π with hA
  have h_eq_hyp_76 : A ≤ exp 65 := sum_le_lem_846
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ log M := Real.log_nonneg hM1
  obtain ⟨-, h_le_hyp_6126⟩ := (zeta_lseries_eq_lem_26 M f a hM hf).2 G hG s
  rw [h_le_hyp_6126, div_eq_mul_inv, norm_mul, norm_mul]
  have hm : ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖ ≤ K * (M : ℝ) ^ 16 * π :=
    norm_le_lem_686 (by positivity) _ s fun t ht =>
      norm_le_lem_308 hM f (hax M f a hM hf ha) (fun t ht => convex_measure_prop_of_norm_sum_lem f a hf ha ht)
        hs0 h_step_hyp_28532 ht
  have h2π : ‖(2 * π : ℂ) ^ s‖ ≤ (2 * π) ^ (12 : ℝ) := by
    have e : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) h_step_hyp_28532
  have hΓ : ‖(Complex.Gamma s)⁻¹‖ ≤ exp (35 * (1 + |s.im|)) := by
    have h := convex_measure_eq_lem_2446 s hs0 h_step_hyp_28532
    unfold abelianHeightsDef_750 at h
    simpa using h
  have h_exp_hyp_50 : (M : ℝ) ^ 16 = exp (16 * log M) := by
    rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hMp]
  calc ‖(2 * π : ℂ) ^ s‖ * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ (2 * π) ^ (12 : ℝ) * exp (35 * (1 + |s.im|)) * (K * (M : ℝ) ^ 16 * π) := by
        gcongr
    _ = A * exp (35 * (1 + |s.im|)) * exp (16 * log M) := by rw [hA, ← h_exp_hyp_50]; ring
    _ ≤ exp 65 * exp (35 * (1 + |s.im|)) * exp (16 * log M) := by gcongr
    _ = exp (65 + 35 * (1 + |s.im|) + 16 * log M) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ exp (100 * (1 + |s.im| + log M)) := by
        apply exp_le_exp.mpr
        have core_arithmetic_eq_of_has_deriv_lem := abs_nonneg s.im
        nlinarith

end Corollaries
