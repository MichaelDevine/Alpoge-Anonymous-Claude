module

public import Proofs.CoreArithmetic.BaseCoreArithmetic2856

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs440.CoreArithmeticNs1222

open AnalyticZeroFree

theorem core_arithmetic_le_of_log_lem_10 {ce C c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h η ε Θ : ℝ} {m κ kl val_fld_1420 N R : ℕ}
    (hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R) (hc : 3000 ≤ c) (e : ℕ)
    (he : 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2) :
    1 ≤ κ ∧ (m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * 2 ^ e ∧ sc.T ≤ (coreArithmeticDef_2856 h : ℝ) ∧ (coreArithmeticDef_2856 h : ℝ) ≤ sc.G ∧
      (κ : ℝ) * ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ ≤ sc.G ^ 4 ∧
      ∀ (MatrixLinearNs730 cf : ℕ) (β : ℝ), MatrixLinearNs730 ≤ C → cf ≤ c → 0 < β → β ≤ h →
        (MatrixLinearNs730 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ 2 ^ e := by
  have hs := hS.prime_val_lt_lem_2
  have hc1 : 1 ≤ c := le_trans (by norm_num) hc
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_le_hyp_13692
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have hh : 0 < h := hS.hh
  have val_fld_6406 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ val_fld_5822 (by omega : 2 ≤ c)).trans hs.prop_fld_1688
  have h_eq_hyp_1070 : sc.T ≤ h := by nlinarith
  have h_mem_hyp_2814 : h ≤ h * sc.T := by nlinarith
  have h_le_hyp_15210 : 100 * h ≤ h * sc.T := by nlinarith
  have h_le_hyp_4734 : 1 ≤ h * sc.T := by nlinarith
  have h_le_hyp_9384 : h * sc.T ≤ (h * sc.T) ^ c := by simpa using pow_le_pow_right₀ h_le_hyp_4734 hc1
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have h_eq_hyp_1020 : sc.lo ≤ sc.Y := le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2
  have h_exp_le_hyp_126 : (h * sc.T) ^ c ≤ sc.Y := hs.convex_measure_le_lem_1784.trans h_eq_hyp_1020
  have hY : h * sc.T ≤ sc.Y := h_le_hyp_9384.trans h_exp_le_hyp_126
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.core_arithmetic_le_lem_838
  have h_step_hyp_32994 : sc.Y ≤ sc.Y ^ sc.n := by simpa using pow_le_pow_right₀ h_le_hyp_11368 hn1
  have h_ne_zero_hyp_1368 : 0 ≤ sc.Y ^ sc.n := pow_nonneg h_mem_hyp_2608.le _
  have hG : h * sc.T ≤ sc.G := h_le_hyp_9384.trans hs.prop_fld_2206
  have h_step_hyp_47188 : h ≤ sc.G := h_mem_hyp_2814.trans hG
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := h_le_hyp_13692.trans sc.polynomial_rings_le_lem_1844
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 hc).trans hS.prop_fld_1952
  have prop_fld_1586 : Θ ≤ sc.T := (by simpa using pow_le_pow_right₀ h_le_hyp_10286 hc1 : Θ ≤ Θ ^ c).trans hS.prop_fld_1952
  have key : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [h1]
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_le_hyp_6660 3) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) := by
          apply Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_le_hyp_6660 3) _) _ (by positivity)
          exact (by ring : (Θ ^ 3) ^ (1000 : ℕ) = Θ ^ 3000).trans_le h_eq_hyp_7168
  have h_le_hyp_2042 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
    have h3 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
    rw [h3]
    apply mul_le_mul_of_nonneg_left _ h_le_hyp_6660
    nlinarith
  have h_step_hyp_39882 : sc.Y ^ (3 * sc.n) ≤ 2 ^ e := by
    rw [← Real.exp_log (pow_pos h_mem_hyp_2608 (3 * sc.n)), ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ e)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [he]
  have hsplit : sc.Y ^ (3 * sc.n) = sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by ring
  have hϖ : (coreArithmeticDef_2856 h : ℝ) = 2 / 5 * h := by
    unfold coreArithmeticDef_2856
    exact Real.coe_toNNReal _ (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.prop_fld_498]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hS.ε_pos) 2))
  · have hm := hS.prop_fld_2256
    nlinarith
  · have hm := hS.prop_fld_2256
    have hk := hS.prop_fld_1410
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_le_hyp_6660
    linarith
  · have hτ : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
    have h_cont_hyp_180 : sc.T ≤ sc.τ * h := by
      have := mul_le_mul_of_nonneg_right hs.prop_fld_2040 hh.le
      rwa [mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at this
    have hB : 10 * h ≤ sc.Y ^ (2 * sc.n) := by
      have : sc.Y ≤ sc.Y ^ (2 * sc.n) := by simpa using pow_le_pow_right₀ h_le_hyp_11368 (by omega : 1 ≤ 2 * sc.n)
      linarith
    have p1 : sc.Y ^ sc.n * sc.T ≤ sc.Y ^ sc.n * (sc.τ * h) := mul_le_mul_of_nonneg_left h_cont_hyp_180 h_ne_zero_hyp_1368
    have p2 : sc.τ * sc.Y ^ sc.n * (10 * h) ≤ sc.τ * sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) :=
      mul_le_mul_of_nonneg_left hB (mul_nonneg hτ.le h_ne_zero_hyp_1368)
    have core_arithmetic_ne_zero_lem_70 : sc.τ * sc.Y ^ (3 * sc.n) ≤ sc.τ * 2 ^ e := mul_le_mul_of_nonneg_left h_step_hyp_39882 hτ.le
    rw [hsplit] at core_arithmetic_ne_zero_lem_70
    nlinarith [p1, p2, core_arithmetic_ne_zero_lem_70]
  · rw [hϖ]
    nlinarith
  · rw [hϖ]
    linarith
  · rw [hϖ]
    have hx0 : 0 ≤ 2 / 5 * h * sc.G ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hceil : (⌈2 / 5 * h * sc.G ^ 2⌉₊ : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 + 1 := (Nat.ceil_lt_add_one hx0).le
    have witt_subspace_eq_lem_336 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_47188 (sq_nonneg sc.G)
      have matrix_linear_eq_lem_9940 : sc.G ^ 3 = sc.G * sc.G ^ 2 := by ring
      rw [matrix_linear_eq_lem_9940]
      exact this
    have core_arithmetic_exists_lem_182 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have hx : 2 / 5 * h * sc.G ^ 2 + 1 ≤ sc.G ^ 3 := by nlinarith
    have h_le_hyp_14424 : (κ : ℝ) ≤ sc.G := hS.prop_fld_1410.trans (prop_fld_1586.trans sc.polynomial_rings_le_lem_1844)
    calc (κ : ℝ) * ⌈2 / 5 * h * sc.G ^ 2⌉₊ ≤ sc.G * sc.G ^ 3 :=
          mul_le_mul h_le_hyp_14424 (hceil.trans hx) (Nat.cast_nonneg _) (by linarith)
      _ = sc.G ^ 4 := by ring
  · intro MatrixLinearNs730 cf β hCf hcf hβ h_step_hyp_57952
    have h_step_hyp_33500 : (MatrixLinearNs730 : ℝ) ≤ sc.Y := by
      have : (MatrixLinearNs730 : ℝ) ≤ C := by exact_mod_cast hCf
      linarith [hS.prop_fld_1402]
    have val_fld_5610 : (MatrixLinearNs730 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_33500 m).trans (pow_le_pow_right₀ h_le_hyp_11368 hS.combinatorics_graph_le_lem_680)
    have h_le_hyp_4640 : 0 ≤ β * sc.T := mul_nonneg hβ.le val_fld_2864.le
    have h_mem_hyp_3552 : β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le
    have hb2 : (β * sc.T) ^ cf ≤ (h * sc.T) ^ c := by
      by_cases hb : β * sc.T ≤ 1
      · exact (pow_le_one₀ h_le_hyp_4640 hb).trans (one_le_pow₀ h_le_hyp_4734)
      · have hb1 : 1 ≤ β * sc.T := le_of_lt (not_le.mp hb)
        exact (pow_le_pow_right₀ hb1 hcf).trans (pow_le_pow_left₀ h_le_hyp_4640 h_mem_hyp_3552 c)
    have h_mem_hyp_4052 : (β * sc.T) ^ cf ≤ sc.Y ^ sc.n := hb2.trans (h_exp_le_hyp_126.trans h_step_hyp_32994)
    calc (MatrixLinearNs730 : ℝ) ^ m * sc.Y ^ sc.n * (β * sc.T) ^ cf ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * sc.Y ^ sc.n :=
          mul_le_mul (mul_le_mul_of_nonneg_right val_fld_5610 h_ne_zero_hyp_1368) h_mem_hyp_4052 (pow_nonneg h_le_hyp_4640 _) (mul_nonneg h_ne_zero_hyp_1368 h_ne_zero_hyp_1368)
      _ = sc.Y ^ (3 * sc.n) := by ring
      _ ≤ 2 ^ e := h_step_hyp_39882

end ArtinDedekindLSeries.Base.ConvexMeasureNs440.CoreArithmeticNs1222
