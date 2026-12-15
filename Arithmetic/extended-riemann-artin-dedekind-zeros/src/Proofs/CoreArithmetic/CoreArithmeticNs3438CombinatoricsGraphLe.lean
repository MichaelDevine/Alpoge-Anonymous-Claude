module
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs3438

open AnalyticZeroFree

theorem combinatorics_graph_le_lem_1742 {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem core_arithmetic_le_lem_3496 {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem core_arithmetic_le_of_exp_lem_8 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have h_eq_hyp_4984 : 0 < Θ := by linarith
  have diff_on_diff_exists_lem_8 : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le h_eq_hyp_4984]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos h_eq_hyp_4984]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem core_arithmetic_le_lem_2428 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (val_fld_2864 : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ val_fld_2864 hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem core_arithmetic_le_of_exp_lem_26 {C polynomialRingsDef_178 IsSumEqPred54 c m κ : ℕ} (hc : (4 * C + 6) * polynomialRingsDef_178 + 2 * C + 2 * IsSumEqPred54 ≤ c) {sc : CoreArithmeticNs3364} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (h_exp_le_hyp_2 : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((polynomialRingsDef_178 : ℝ) / ε) ^ (2 * m) * sc.T ^ IsSumEqPred54 ≤ N₁ ∧
      (N₁ : ℝ) * (polynomialRingsDef_178 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) * sc.T ^ (2 * IsSumEqPred54) ≤ q' := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_eq_hyp_4984 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h_le_hyp_2356 : 2 ≤ Θ := by linarith
  have val_fld_2864 : 0 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_2334 : sc.T ≤ Θ ^ Θ := core_arithmetic_le_of_exp_lem_8 hΘ h_exp_le_hyp_2
  have hc' : ((4 * C + 6) * polynomialRingsDef_178 + 2 * C + 2 * IsSumEqPred54 : ℝ) ≤ c := by exact_mod_cast hc
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_mem_hyp_704 : (0 : ℝ) ≤ polynomialRingsDef_178 := Nat.cast_nonneg polynomialRingsDef_178
  have h_le_hyp_2864 : (0 : ℝ) ≤ IsSumEqPred54 := Nat.cast_nonneg IsSumEqPred54
  have h_le_hyp_11986 : (polynomialRingsDef_178 : ℝ) ≤ Θ ^ polynomialRingsDef_178 := combinatorics_graph_le_lem_1742 h_le_hyp_2356 polynomialRingsDef_178
  constructor
  · have log_height_le_lem_26 : (polynomialRingsDef_178 : ℝ) / ε = polynomialRingsDef_178 * Θ ^ C := by
      rw [hε, Real.rpow_neg h_le_hyp_6660, div_inv_eq_mul, Real.rpow_natCast]
    have h_ne_zero_hyp_1368 : 0 ≤ (polynomialRingsDef_178 : ℝ) / ε := by rw [log_height_le_lem_26]; positivity
    have hA : (polynomialRingsDef_178 : ℝ) / ε ≤ Θ ^ (C + polynomialRingsDef_178) := by
      rw [log_height_le_lem_26, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right h_le_hyp_11986 (by positivity)
    have h1 : ((polynomialRingsDef_178 : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + polynomialRingsDef_178 : ℕ) : ℝ) * (2 * Θ)) :=
      core_arithmetic_le_lem_3496 h_le_hyp_10286 h_ne_zero_hyp_1368 hA (by push_cast; linarith)
    have h2 : sc.T ^ IsSumEqPred54 ≤ Θ ^ ((IsSumEqPred54 : ℝ) * Θ) := core_arithmetic_le_lem_2428 h_le_hyp_6660 val_fld_2864 h_le_hyp_2334 IsSumEqPred54
    have h_step_hyp_47216 : 2 * (C : ℝ) + 2 * polynomialRingsDef_178 + IsSumEqPred54 ≤ c := by nlinarith [mul_nonneg val_fld_5594 h_mem_hyp_704]
    have matrix_linear_eq_lem_5150 : ((C + polynomialRingsDef_178 : ℕ) : ℝ) * (2 * Θ) + IsSumEqPred54 * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_hyp_47216) h_le_hyp_6660]
    calc ((polynomialRingsDef_178 : ℝ) / ε) ^ (2 * m) * sc.T ^ IsSumEqPred54
        ≤ Θ ^ (((C + polynomialRingsDef_178 : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((IsSumEqPred54 : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg val_fld_2864 _) (Real.rpow_nonneg h_le_hyp_6660 _)
      _ = Θ ^ (((C + polynomialRingsDef_178 : ℕ) : ℝ) * (2 * Θ) + IsSumEqPred54 * Θ) := (Real.rpow_add h_eq_hyp_4984 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 matrix_linear_eq_lem_5150
      _ ≤ N₁ := hN₁
  · have h_card_le_hyp_188 : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP h_le_hyp_6660]
      linarith
    have g1 : (polynomialRingsDef_178 : ℝ) ^ (2 * m) ≤ Θ ^ ((polynomialRingsDef_178 : ℝ) * (2 * Θ)) :=
      core_arithmetic_le_lem_3496 h_le_hyp_10286 h_mem_hyp_704 h_le_hyp_11986 (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * polynomialRingsDef_178)) :=
      core_arithmetic_le_lem_3496 h_le_hyp_10286 (by positivity) h_card_le_hyp_188 (by norm_num)
    have coreArithmeticDef_2204 : sc.T ^ (2 * IsSumEqPred54) ≤ Θ ^ (((2 * IsSumEqPred54 : ℕ) : ℝ) * Θ) :=
      core_arithmetic_le_lem_2428 h_le_hyp_6660 val_fld_2864 h_le_hyp_2334 _
    have h_step_hyp_47216 : (4 * C + 6) * (polynomialRingsDef_178 : ℝ) + 2 * IsSumEqPred54 ≤ c := by linarith
    have matrix_linear_eq_lem_5150 : (polynomialRingsDef_178 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * polynomialRingsDef_178) + ((2 * IsSumEqPred54 : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_step_hyp_47216) h_le_hyp_6660,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) h_mem_hyp_704) (sub_nonneg.2 h_le_hyp_10286)]
    have hB : (polynomialRingsDef_178 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) * sc.T ^ (2 * IsSumEqPred54)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (polynomialRingsDef_178 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) * sc.T ^ (2 * IsSumEqPred54)
          ≤ Θ ^ ((polynomialRingsDef_178 : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * polynomialRingsDef_178))
              * Θ ^ (((2 * IsSumEqPred54 : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg h_le_hyp_6660 _)) coreArithmeticDef_2204
              (pow_nonneg val_fld_2864 _) (mul_nonneg (Real.rpow_nonneg h_le_hyp_6660 _) (Real.rpow_nonneg h_le_hyp_6660 _))
        _ = Θ ^ ((polynomialRingsDef_178 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * polynomialRingsDef_178)
              + ((2 * IsSumEqPred54 : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add h_eq_hyp_4984, Real.rpow_add h_eq_hyp_4984]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 matrix_linear_eq_lem_5150
    calc (N₁ : ℝ) * (polynomialRingsDef_178 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) * sc.T ^ (2 * IsSumEqPred54)
        = N₁ * ((polynomialRingsDef_178 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * polynomialRingsDef_178) * sc.T ^ (2 * IsSumEqPred54)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs3438

end
