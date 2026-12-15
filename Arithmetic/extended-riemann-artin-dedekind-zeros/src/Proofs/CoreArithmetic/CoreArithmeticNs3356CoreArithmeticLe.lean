module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3356

theorem core_arithmetic_le_lem_2638 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem core_arithmetic_prop_lem_3416 {k σ' Y IsMvpolyPolyLePred38 artinGaloisDef_1172 h_log_card_eq_hyp MatrixLinearNs766 NF o ε T M Θ c Pl lo hi ϖ q g MatrixLinearNs1734 Dg I I' r e₀ : ℝ}
    (hk : 3 ≤ k) (h_mem_hyp_2636 : k ≤ T) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1) (h_le_hyp_2542 : o * T ^ 10 ≤ ε)
    (h_mem_hyp_2608 : 0 ≤ Y) (h_le_hyp_13478 : Y ≤ IsMvpolyPolyLePred38) (h_le_hyp_11108 : IsMvpolyPolyLePred38 ≤ T) (h_step_hyp_61424 : 0 ≤ artinGaloisDef_1172) (h_le_hyp_470 : artinGaloisDef_1172 ≤ T) (h_le_hyp_2506 : 0 ≤ h_log_card_eq_hyp) (h_step_hyp_34626 : h_log_card_eq_hyp ≤ artinGaloisDef_1172)
    (h_le_hyp_7816 : 0 ≤ MatrixLinearNs766) (h_le_hyp_7046 : MatrixLinearNs766 ≤ T)
    (h_mem_hyp_3830 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_le_hyp_10944 : IsMvpolyPolyLePred38 ^ 2 ≤ 2 * M * Θ) (h_card_le_hyp_428 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 200 ≤ c) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) (h_le_hyp_3136 : 1 ≤ lo) (h_exp_hyp_76 : lo ≤ hi) (h_le_hyp_13970 : 4 * lo ≤ k * σ')
    (hq : q = √M * Θ * ϖ) (hg0 : 0 ≤ g) (h_eq_hyp_8004 : g ≤ o)
    (h_le_hyp_11802 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4) + (lo * MatrixLinearNs766 + lo * g + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_le_hyp_13278 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * MatrixLinearNs1734 - Dg - 2 * Pl -
        ((((k + 1) * (σ' * o + 4 + lo * g) + k * σ' * o + lo * (q + o)) * IsMvpolyPolyLePred38) +
          o * (k * (σ' * (h_log_card_eq_hyp + o)) + lo * (MatrixLinearNs766 + q + o))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - (k * (3 * (σ' * o) + 10) + (3 * (lo * g) + 10)) * Y ≤ I) :
    k * σ' * MatrixLinearNs1734 - Dg - (c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 + k * σ' * ε) ≤ I := by
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_11494 : 0 ≤ σ' := by linarith
  have h_le_hyp_14304 : 0 ≤ IsMvpolyPolyLePred38 := h_mem_hyp_2608.trans h_le_hyp_13478
  have h_le_hyp_4526 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le (by linarith) hσ
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have hK0 : 0 ≤ k * σ' := by linarith
  have hU : 0 ≤ k * σ' * o := mul_nonneg hK0 h_le_hyp_1724
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_eq_hyp_4784 : Y ≤ T := h_le_hyp_13478.trans h_le_hyp_11108
  have h_eq_hyp_6070 : 2 * Pl + 14 * (k + 1) * IsMvpolyPolyLePred38 + lo * q * IsMvpolyPolyLePred38 + o * (lo * q) ≤
      c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 := by
    rcases h_mem_hyp_3830 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_card_le_hyp_428
      have hY : IsMvpolyPolyLePred38 = 0 :=
        le_antisymm (core_arithmetic_le_lem_2638 h_le_hyp_14304 le_rfl (by linarith [h_le_hyp_10944])) h_le_hyp_14304
      have hq' : q = 0 := by simp [hq]
      rw [hP, hY, hq']
      simp
    · have prop_fld_1538 : 0 ≤ M := by linarith
      have h_le_hyp_6660 : 0 ≤ Θ := by linarith
      have hs0 : 0 ≤ √M := Real.sqrt_nonneg _
      have hss : √M ^ 2 = M :=    Real.sq_sqrt prop_fld_1538
      have h_ne_zero_hyp_1010 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
      have hs1 : √M ≤ M := by
        calc √M ≤ √M * √M := le_mul_of_one_le_right hs0 h_ne_zero_hyp_1010
          _ = M := Real.mul_self_sqrt prop_fld_1538
      have h_le_hyp_2356 : Θ ≤ Θ ^ 2 := le_self_pow₀ hΘ (by norm_num)
      have polynomial_rings_eq_lem_1442 : 0 ≤ q := by rw [hq]; exact mul_nonneg (mul_nonneg hs0 h_le_hyp_6660) h_ne_zero_hyp_1776
      have h_le_hyp_14318 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM hΘ
      have h_le_hyp_4182 : IsMvpolyPolyLePred38 ≤ 2 * M * Θ := by
        rcases le_total IsMvpolyPolyLePred38 1 with h | h
        · linarith
        · have : IsMvpolyPolyLePred38 ≤ IsMvpolyPolyLePred38 ^ 2 := le_self_pow₀ h (by norm_num)
          linarith
      have h_step_hyp_56714 : q ≤ M * Θ ^  2 * ϖ := by
        have h1 : √M * Θ ≤ M *    Θ ^ 2 := mul_le_mul hs1 h_le_hyp_2356 h_le_hyp_6660 prop_fld_1538
        rw [hq]
        exact mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_1776
      have hV0 : 0 ≤ M * Θ ^ 2    * ϖ := by positivity
      have h_le_hyp_138 : q * IsMvpolyPolyLePred38 ≤ 2 * (M * Θ ^ 2 * ϖ) := by
        have hsq : (q * IsMvpolyPolyLePred38) ^ 2 ≤ (2 * (M * Θ ^ 2 * ϖ)) ^ 2 := by
          have e : (q * IsMvpolyPolyLePred38) ^ 2 = M * Θ ^ 2 * ϖ ^ 2 * IsMvpolyPolyLePred38 ^ 2 := by
            calc (q * IsMvpolyPolyLePred38) ^ 2 = √M ^ 2 * Θ ^ 2 * ϖ ^ 2 * IsMvpolyPolyLePred38 ^ 2 := by rw [hq]; ring
              _ = M * Θ ^ 2 *     ϖ ^ 2 * IsMvpolyPolyLePred38 ^ 2 := by rw [hss]
          rw [e]
          have h1 : M * Θ ^ 2     * ϖ ^ 2 * IsMvpolyPolyLePred38 ^ 2 ≤ M * Θ ^ 2 * ϖ ^ 2 * (2 * M * Θ) :=
            mul_le_mul_of_nonneg_left h_le_hyp_10944 (by positivity)
          have h_ne_zero_hyp_1552 : Θ ≤ 2 * Θ ^ 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1552 (by positivity : 0 ≤ 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2))
          have e2 : M * Θ ^ 2     * ϖ ^ 2 * (2 * M * Θ) = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * Θ := by ring
          have matrix_linear_eq_lem_9940 : (2 * (M * Θ ^ 2 * ϖ)) ^ 2 = 2 * (M ^ 2 * Θ ^ 2 * ϖ ^ 2) * (2 * Θ ^ 2) := by ring
          rw [matrix_linear_eq_lem_9940]
          linarith
        exact core_arithmetic_le_lem_2638             (mul_nonneg polynomial_rings_eq_lem_1442 h_le_hyp_14304) (by linarith) hsq
      have h_le_hyp_12670 : lo * q ≤ hi  * (M * Θ ^ 2 * ϖ) := mul_le_mul h_exp_hyp_76 h_step_hyp_56714 polynomial_rings_eq_lem_1442 (by linarith)
      have h_step_hyp_19656 : lo * (q *    IsMvpolyPolyLePred38) ≤ hi * (2 * (M * Θ ^ 2 * ϖ)) :=
        mul_le_mul h_exp_hyp_76 h_le_hyp_138 (mul_nonneg polynomial_rings_eq_lem_1442 h_le_hyp_14304) (by linarith)
      have h_log_le_hyp_20 : o * (lo * q) ≤ lo * q := mul_le_of_le_one_left (mul_nonneg h_le_hyp_15048 polynomial_rings_eq_lem_1442) h_le_hyp_1830
      have h_le_hyp_9796 : (k + 1) * IsMvpolyPolyLePred38 ≤ (2 * k) * (2 * M * Θ) := mul_le_mul (by linarith) h_le_hyp_4182 h_le_hyp_14304 (by linarith)
      have h_le_hyp_13374 : M * Θ ≤ M *  Θ ^ 2 := mul_le_mul_of_nonneg_left h_le_hyp_2356 prop_fld_1538
      have h_step_hyp_36350 : k * (M * Θ)  ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left h_le_hyp_13374 core_arithmetic_exists_lem_758
      have h_prod_ne_zero_hyp_6 : 0 ≤ k * (M * Θ ^ 2) := by positivity
      have h_step_hyp_14360 : M ≤ k * (M * Θ ^ 2) := by
        have h1 : M ≤ M * Θ ^     2 := le_mul_of_one_le_right prop_fld_1538 (by linarith)
        have h2 : M * Θ ^ 2 ≤     k * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have h_step_hyp_42952 := mul_le_mul_of_nonneg_right hc h_prod_ne_zero_hyp_6
      have h_le_hyp_6732 : 0 ≤ hi * (M  * Θ ^ 2 * ϖ) := mul_nonneg (by linarith) hV0
      have h_mem_hyp_452 := mul_le_mul_of_nonneg_right hc h_le_hyp_6732
      have core_arithmetic_eq_lem_23628 : c * Θ ^ 2 * (M * (hi * ϖ + k)) / 2 =
          c * (k * (M * Θ ^ 2))   / 2 + c * (hi * (M * Θ ^ 2 * ϖ)) / 2 := by ring
      have h_eq_hyp_5750 : lo * q * IsMvpolyPolyLePred38 = lo * (q * IsMvpolyPolyLePred38) := by ring
      rw [core_arithmetic_eq_lem_23628, h_eq_hyp_5750]
      linarith
  have h_le_hyp_8226 : lo ≤ k * σ' / 4 := by linarith
  have h_le_hyp_6036 : lo * o ≤ k * σ' * o / 4 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_8226 h_le_hyp_1724
    linarith
  have hlg : lo * g ≤ k * σ' * o / 4 := le_trans (mul_le_mul_of_nonneg_left h_eq_hyp_8004 h_le_hyp_15048) h_le_hyp_6036
  have h_eq_hyp_3330 : 0 ≤ lo * g := mul_nonneg h_le_hyp_15048 hg0
  have schemes_curves_mem_lem_272 : k + 1 ≤ 2 * k := by linarith
  have h_le_hyp_6266 : k + 1 ≤ 2 * T := by linarith
  have hA1 : (k + 1) * (σ' * o) ≤ 2 * (k * σ' * o) := by
    have := mul_le_mul_of_nonneg_right schemes_curves_mem_lem_272 (mul_nonneg h_le_hyp_11494 h_le_hyp_1724)
    linarith
  have hA2 : (k + 1) * (lo * g) ≤ (2 * T) * (k * σ' * o / 4) := mul_le_mul h_le_hyp_6266 hlg h_eq_hyp_3330 (by linarith)
  have hS1 : (k + 1) * (σ' * o + lo * g) * IsMvpolyPolyLePred38 ≤ (2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4)) * T := by
    have h : (k + 1) * (σ' * o + lo * g) ≤ 2 * (k * σ' * o) + (2 * T) * (k * σ' * o / 4) := by
      have e : (k + 1) * (σ' * o + lo * g) = (k + 1) * (σ' * o) + (k + 1) * (lo * g) := by ring
      linarith
    exact mul_le_mul h h_le_hyp_11108 h_le_hyp_14304 (by positivity)
  have hS2 : k * σ' * o * IsMvpolyPolyLePred38 ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_le_hyp_11108 hU
  have val_fld_3972 : lo * o * IsMvpolyPolyLePred38 ≤ k * σ' * o / 4 * T := mul_le_mul h_le_hyp_6036 h_le_hyp_11108 h_le_hyp_14304 (by positivity)
  have h_step_hyp_53864 : k * σ' * o * (h_log_card_eq_hyp + o) ≤ k * σ' * o * (T + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h_step_hyp_56638 : lo * o * (MatrixLinearNs766 + o) ≤ k * σ' * o / 4 * (T + 1) :=
    mul_le_mul h_le_hyp_6036 (by linarith) (by linarith) (by positivity)
  have h_sum_hyp_354 : o ≤ k * σ' * o := le_mul_of_one_le_left h_le_hyp_1724 h_le_hyp_4526
  have val_fld_2704 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr h_eq_hyp_4784 h_mem_hyp_2608 h_le_hyp_1724
    have h2 : o * T ≤ k * σ' * o * T := mul_le_mul_of_nonneg_right h_sum_hyp_354 (by linarith)
    linarith
  have h_le_hyp_9266 : NF + Y ≤ k * σ' * (3 * T + 10) := by
    have h1 : k * σ' * artinGaloisDef_1172 ≤ k * σ' * T := mul_le_mul_of_nonneg_left h_le_hyp_470 hK0
    have h2 : k * σ' * o ≤ k * σ' := mul_le_of_le_one_right hK0 h_le_hyp_1830
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right core_arithmetic_exists_lem_758 hσ
    have h4 : lo * MatrixLinearNs766 ≤ k * σ' / 4 * T := mul_le_mul h_le_hyp_8226 h_le_hyp_7046 h_le_hyp_7816 (by positivity)
    have h5 : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_le_hyp_4526
    have e1 : k * (σ' * artinGaloisDef_1172 + σ' * o + 4) = k * σ' * artinGaloisDef_1172 + k * σ' * o + 4 * k := by ring
    linarith
  have h_norm_le_hyp_38 : (NF + Y) * e₀ ≤ k * σ' * (3 * T + 10) * (11 * o) :=
    mul_le_mul h_le_hyp_9266 he₀ h_le_hyp_13278 (by positivity)
  have h_step_hyp_7288 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_le_hyp_13278 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by
      have h3 : o * o ≤ o := mul_le_of_le_one_left h_le_hyp_1724 h_le_hyp_1830
      have e : (11 * o) ^ 2 = 121 * (o * o) := by ring
      linarith
    linarith
  have h_le_hyp_1014 : k * σ' * o * Y ≤ k * σ' * o * T := mul_le_mul_of_nonneg_left h_eq_hyp_4784 hU
  have h_le_hyp_7982 : lo * g * Y ≤ k * σ' * o / 4 * T := mul_le_mul hlg h_eq_hyp_4784 h_mem_hyp_2608 (by positivity)
  have h_le_hyp_11438 : (k + 1) * Y ≤ (k + 1) * IsMvpolyPolyLePred38 := mul_le_mul_of_nonneg_left h_le_hyp_13478 (by linarith)
  have h_le_hyp_9736 : 43 * T + 173 ≤ T ^ 2 := by
    have h1 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
    have e : T ^ 2 = T * T := by ring
    linarith
  have h_eq_hyp_7790 : (2 : ℝ) ≤ T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num)))
  have h_ne_zero_hyp_2010 : 2 * T ^ 2 ≤ T ^ 10 := by
    calc 2 * T ^ 2 ≤ T ^ 8 * T ^ 2 := mul_le_mul_of_nonneg_right h_eq_hyp_7790 (sq_nonneg T)
      _ = T ^ 10 := by ring
  have val_fld_4958 := mul_le_mul_of_nonneg_left h_le_hyp_9736 hU
  have polynomial_rings_le_lem_644 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 hU
  have h_lt_hyp_20 : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_le_hyp_2542 hK0
  have hUT : 0 ≤ k * σ' * o * T := by positivity
  linarith [hI', hI, h_eq_hyp_6070, hS1, hS2, val_fld_3972, h_step_hyp_53864, h_step_hyp_56638, val_fld_2704, h_norm_le_hyp_38, h_step_hyp_7288, h_le_hyp_1014, h_le_hyp_7982, h_le_hyp_11438, val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20]

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3356
