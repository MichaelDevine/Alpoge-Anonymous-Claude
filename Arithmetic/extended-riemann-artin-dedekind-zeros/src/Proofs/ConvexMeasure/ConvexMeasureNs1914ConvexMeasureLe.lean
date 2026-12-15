module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1914

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

theorem convex_measure_le_lem_3788 (M : ℝ) : ∃ ω : ConvexMeasureNs10, M ≤ ω.Λ := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 7 ⌈Real.exp M⌉₊)
  have h7 : 7 ≤ p := le_trans (le_max_left _ _) hp
  have matrix_linear_eq_lem_5150 : Real.exp M ≤ p :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : 0 < Real.log p := Real.log_pos hp1
  classical
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨ConvexMeasureNs10.mk {P} (fun Q => if Q = P then 1 else 0) (Real.log p) hpos ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    exact h7
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ, if_pos rfl]
    show (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (p : ℝ)
    rw [div_self hpos.ne']
  · show M ≤ Real.log (p : ℝ)
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos M) matrix_linear_eq_lem_5150

theorem log_le_lem_788 {a G K r : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (h_norm_le_hyp_162 : r ≤ K) (h_le_hyp_14488 : K ≤ a) :
    a ^ 10 * G + 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) + r + 2 ≤ 2 * a ^ 10 * G ∧
    a ^ 10 * G ^ 2 + (r + 2) * (2 * a ^ 10 * G) ^ 6 * Real.log ((2 * a ^ 10 * G) ^ 9) ≤
      (2 * a ^ 10 * G) ^ 9 / 10 ^ 9 := by
  have polynomial_rings_lt_lem_106 : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos polynomial_rings_lt_lem_106
  have val_fld_2938 : 1 ≤ G := le_trans (one_le_pow₀ polynomial_rings_lt_lem_106) hG
  have h_ne_zero_hyp_1506 : 0 < G := lt_of_lt_of_le one_pos val_fld_2938
  have h_step_hyp_48100 : 1 ≤ a ^ 10 := one_le_pow₀ polynomial_rings_lt_lem_106
  constructor
  · have diff_on_diff_exists_lem_8 : Real.log (a / (a ^ 10)⁻¹) ≤ 11 * a := by
      rw [div_inv_eq_mul, ← pow_succ', Real.log_pow]
      have := Real.log_le_sub_one_of_pos ha0
      push_cast
      nlinarith
    have h_log_le_hyp_998 : 0 ≤ Real.log (a / (a ^ 10)⁻¹) := by
      apply Real.log_nonneg
      rw [div_inv_eq_mul, ← pow_succ']
      exact one_le_pow₀ polynomial_rings_lt_lem_106
    have h1 : 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) ≤ 20 * (2 * a) * a * (12 * a) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ha0.le
      linarith
    have h7 : 10 ^ 5 ≤ a ^ 7 := le_trans ha (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num))
    have h3 : 1 ≤ a ^ 3 := one_le_pow₀ polynomial_rings_lt_lem_106
    have h_le_hyp_11718 : a ^ 10 = a ^ 7 * a ^ 3 := by ring
    have h4 : 482 * a ^ 3 ≤ a ^ 10 := by rw [h_le_hyp_11718]; nlinarith
    have h5 : a ≤ a ^ 3 := le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)
    have core_arithmetic_eq_lem_23628 : 480 * a ^ 3 + a + 2 ≤ a ^ 10 := by nlinarith
    have h_dvd_hyp_98 : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) val_fld_2938
    nlinarith
  · set S₁ := 2 * a ^ 10 * G with hS₁
    have hS1 : 10 ^ 10 ≤ S₁ := by
      have : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
        calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
          _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha 10
      have : a ^ 10 ≤ S₁ := by rw [hS₁]; nlinarith
      linarith [show (10 : ℝ) ^ 10 ≤ 10 ^ 50 by norm_num]
    have hS0 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS1
    have val_fld_6544 : 1 ≤ S₁ := le_trans (by norm_num) hS1
    have hD : a ^ 10 * G ^ 2 ≤ S₁ ^ 2 := by
      rw [hS₁]
      have : a ^ 10 ≤ a ^ 20 := pow_le_pow_right₀ polynomial_rings_lt_lem_106 (by norm_num)
      nlinarith [sq_nonneg G, mul_pos h_ne_zero_hyp_1506 h_ne_zero_hyp_1506]
    have norm_le_lem_480 : r + 2 ≤ S₁ := by
      have : a + 2 ≤ 3 * a := by linarith
      have : 3 * a ≤ S₁ := by
        rw [hS₁]
        have h_eq_hyp_32 : 2 ≤ a ^ 9 := le_trans (by norm_num) (le_trans ha (le_self_pow₀ polynomial_rings_lt_lem_106 (by norm_num)))
        have h_step_hyp_9214 : a ^ 10 = a * a ^ 9 := by ring
        have h_step_hyp_34306 : 2 * a ≤ a ^ 10 := by rw [h_step_hyp_9214]; nlinarith
        have : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) val_fld_2938
        nlinarith
      linarith
    have hlg : Real.log (S₁ ^ 9) ≤ 9 * S₁ := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hS0
      push_cast
      linarith
    have h_eq_hyp_3330 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ val_fld_6544)
    have hmid : (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ * S₁ ^ 6 * (9 * S₁) := by
      apply mul_le_mul _ hlg h_eq_hyp_3330 (by positivity)
      exact mul_le_mul_of_nonneg_right norm_le_lem_480 (by positivity)
    have hsq : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ val_fld_6544 (by norm_num)
    have h_eq_hyp_32 : S₁ ^ 9 = S₁ * S₁ ^ 8 := by ring
    have hfin : 10 * S₁ ^ 8 ≤ S₁ ^ 9 / 10 ^ 9 := by
      rw [h_eq_hyp_32, le_div_iff₀ (by norm_num)]
      have : 0 ≤ S₁ ^ 8 := by positivity
      nlinarith
    have : S₁ * S₁ ^ 6 * (9 * S₁) = 9 * S₁ ^ 8 := by ring
    linarith

theorem convex_measure_le_of_sqrt_lem {d e m ε : ℝ} (core_arithmetic_exists_lem_828 : 0 ≤ d) (he0 : 0 ≤ e) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε)
    (hd : d ≤ Real.sqrt 2 * m + 4 * ε) (he : e ^ 2 ≤ d ^ 2 / 2) : e ≤ m + 3 * ε := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hsq : d ^ 2 ≤ (Real.sqrt 2 * m + 4 * ε) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
  have hx2 : (Real.sqrt 2 * m + 4 * ε) ^ 2 = 2 * m ^ 2 + 8 * Real.sqrt 2 * (m * ε) + 16 * ε ^ 2 := by
    rw [add_sq, mul_pow, hs]
    ring
  have hk : Real.sqrt 2 * (m * ε) ≤ 3 / 2 * (m * ε) := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm0 hε0)
  have matrix_linear_eq_lem_6442 : e ^ 2 ≤ (m + 3 * ε) ^ 2 := by nlinarith
  nlinarith

theorem convex_measure_le_of_exp_lem_20 {L ε m s e₅ : ℝ} (val_fld_2330 : 5000 ≤ L) (h_eq_hyp_1590 : ε = Real.exp (L * (-(1 / 27))))
    (h_le_hyp_5278 : e₅ = Real.exp (L * (-(1 / 243)))) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ≤ Real.exp (L * (1 / 200))) (hs : s ≤ Real.exp (L * (1 / 200))) :
    20 * ε * (m + s + 1) ≤ e₅ ^ 2 := by
  have hB1 : 1 ≤ Real.exp (L * (1 / 200)) := Real.one_le_exp (by linarith)
  have hε0 : 0 ≤ ε := by rw [h_eq_hyp_1590]; exact (Real.exp_pos _).le
  have h1 : 20 * ε * (m + s + 1) ≤ 60 * (ε * Real.exp (L * (1 / 200))) := by nlinarith
  have h2 : ε * Real.exp (L * (1 / 200)) = Real.exp (L * (-(1 / 27)) + L * (1 / 200)) := by
    rw [h_eq_hyp_1590, ← Real.exp_add]
  have h3 : e₅ ^ 2 = Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    rw [h_le_hyp_5278, sq, Real.exp_add]
  have h_le_hyp_4054 : (60 : ℝ) ≤ Real.exp 59 := by linarith [Real.add_one_le_exp (59 : ℝ)]
  have h4 : 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) ≤
      Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    calc 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200))
        ≤ Real.exp 59 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) :=
          mul_le_mul_of_nonneg_right h_le_hyp_4054 (Real.exp_pos _).le
      _ = Real.exp (59 + (L * (-(1 / 27)) + L * (1 / 200))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  rw [h2] at h1
  linarith

theorem norm_le_lem_1052 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem log_exp_le_lem_158 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    5000 ≤ Real.log sc.T ∧ ConvexMeasureNs1482.tendstoDef sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) ∧
      ConvexMeasureNs1482.tendstoDef sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) ∧
      sc.T ^ (1 / 200 : ℝ) = Real.exp (Real.log sc.T * (1 / 200)) ∧ ConvexMeasureNs1482.tendstoDef sc 3 ≤ 1 / 2 := by
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_5458
  have matrix_linear_eq_lem_5150 : ∀ x : ℝ, sc.T ^ x = Real.exp (Real.log sc.T * x) := fun x => Real.rpow_def_of_pos val_fld_2864 x
  have val_fld_2330 : 5000 ≤ Real.log sc.T := by
    have h_step_hyp_48100 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) val_fld_5458
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_eq_hyp_1590 : ConvexMeasureNs1482.tendstoDef sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [matrix_linear_eq_lem_5150]
    norm_num
  have h_le_hyp_5278 : ConvexMeasureNs1482.tendstoDef sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [matrix_linear_eq_lem_5150]
    norm_num
  refine ⟨val_fld_2330, h_eq_hyp_1590, h_le_hyp_5278, matrix_linear_eq_lem_5150 _, ?_⟩
  rw [h_eq_hyp_1590]
  have h1 : Real.exp (Real.log sc.T * (-(1 / 27))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1914
