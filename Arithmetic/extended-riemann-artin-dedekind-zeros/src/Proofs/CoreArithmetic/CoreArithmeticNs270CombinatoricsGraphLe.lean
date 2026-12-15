module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs270

theorem combinatorics_graph_le_lem_1326 {k σ' Y IsMvpolyPolyLePred38 artinGaloisDef_1172 NF o ε T M Θ c Pl hw MatrixLinearNs1734 Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (h_le_hyp_1724 : 0 ≤ o) (h_le_hyp_1830 : o ≤ 1) (h_le_hyp_2542 : o * T ^ 10 ≤ ε)
    (h_mem_hyp_2608 : 0 ≤ Y) (h_le_hyp_13478 : Y ≤ IsMvpolyPolyLePred38) (h_le_hyp_11108 : IsMvpolyPolyLePred38 ≤ T) (h_step_hyp_61424 : 0 ≤ artinGaloisDef_1172) (h_le_hyp_470 : artinGaloisDef_1172 ≤ T) {h_log_card_eq_hyp : ℝ} (h_le_hyp_2506 : 0 ≤ h_log_card_eq_hyp) (h_step_hyp_34626 : h_log_card_eq_hyp ≤ artinGaloisDef_1172)
    (h_mem_hyp_3830 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (h_le_hyp_3380 : IsMvpolyPolyLePred38 ≤ 2 * M * Θ) (h_card_le_hyp_428 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (h_le_hyp_11802 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * artinGaloisDef_1172 + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (h_le_hyp_13278 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * MatrixLinearNs1734 - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * IsMvpolyPolyLePred38 + o * (k * (σ' * (h_log_card_eq_hyp + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * MatrixLinearNs1734 - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_11494 : 0 ≤ σ' := by linarith
  have h_le_hyp_14304 : 0 ≤ IsMvpolyPolyLePred38 := h_mem_hyp_2608.trans h_le_hyp_13478
  have h_le_hyp_4526 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have h_eq_hyp_6070 : 2 * Pl + 14 * (k * IsMvpolyPolyLePred38) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases h_mem_hyp_3830 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl h_card_le_hyp_428
      have hY : IsMvpolyPolyLePred38 = 0 := le_antisymm (by simpa using h_le_hyp_3380) h_le_hyp_14304
      subst hP hY
      simp
    · have prop_fld_1538 : 0 ≤ M := by linarith
      have h_le_hyp_6660 : 0 ≤ Θ := by linarith
      have h_le_hyp_2356 : Θ ≤ Θ ^ 2 := by nlinarith
      have h_card_le_hyp_364 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right prop_fld_1538 (by nlinarith)
      have h1 : IsMvpolyPolyLePred38 ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left h_le_hyp_2356 prop_fld_1538
        linarith
      have h2 : k * IsMvpolyPolyLePred38 ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_758
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have core_arithmetic_eq_lem_23628 : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have h_step_hyp_29270 : 0 ≤ k * σ' * o := by positivity
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_ne_zero_hyp_2010 : 40 * T ≤ T ^ 10 := by
    have h_eq_hyp_32 : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ val_fld_5822 (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * IsMvpolyPolyLePred38 ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left h_le_hyp_11108 (by positivity)
  have det_eq_lem_132 : o * (k * (σ' * (h_log_card_eq_hyp + o))) ≤ k * σ' * o * (T + 1) := by
    have : h_log_card_eq_hyp + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this h_step_hyp_29270
    have e : o * (k * (σ' * (h_log_card_eq_hyp + o))) = k * σ' * o * (h_log_card_eq_hyp + o) := by ring
    rw [e]; exact h
  have h_le_hyp_13608 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (h_le_hyp_13478.trans h_le_hyp_11108) h_mem_hyp_2608 h_le_hyp_1724
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right h_le_hyp_4526 (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have h_le_hyp_13894 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * artinGaloisDef_1172) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left h_le_hyp_470 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * artinGaloisDef_1172) = k * σ' * artinGaloisDef_1172 := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left h_le_hyp_1830 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right core_arithmetic_exists_lem_758 hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) h_le_hyp_4526
      linarith [h_le_hyp_13478.trans h_le_hyp_11108]
    have e1 : k * (σ' * artinGaloisDef_1172 + σ' * o + 4) = k * (σ' * artinGaloisDef_1172) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have h_le_hyp_1842 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul h_le_hyp_13894 he₀ h_le_hyp_13278 (by positivity)
    linarith
  have h_le_hyp_10968 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ h_le_hyp_13278 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left h_le_hyp_1724 h_le_hyp_4526
    linarith
  have h_step_hyp_47216 : 5 * (k * σ' * o) * IsMvpolyPolyLePred38 + o * (k * (σ' * (h_log_card_eq_hyp + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) h_ne_zero_hyp_2010
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 h_step_hyp_29270
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left h_le_hyp_2542 (by positivity)
      linarith [this]
    have h_le_hyp_15094 : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have h_step_hyp_15586 : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * IsMvpolyPolyLePred38 + 10 * (k * IsMvpolyPolyLePred38) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * IsMvpolyPolyLePred38 :=
      mul_le_mul_of_nonneg_left h_le_hyp_13478 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * IsMvpolyPolyLePred38 = 3 * (k * σ' * o) * IsMvpolyPolyLePred38 + 10 * (k * IsMvpolyPolyLePred38) := by ring
    linarith
  have matrix_linear_eq_lem_5150 : k * ((σ' * o + 4) + σ' * o) * IsMvpolyPolyLePred38 = 2 * (k * σ' * o) * IsMvpolyPolyLePred38 + 4 * (k * IsMvpolyPolyLePred38) := by ring
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs270
