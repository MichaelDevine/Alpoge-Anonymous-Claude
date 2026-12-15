module

public import Proofs.CoreArithmetic.CoreArithmeticNs436CoreArithmeticStruct188
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

set_option maxHeartbeats 800000 in
theorem log_le_lem_94 (hH : IsExpGaloisExistsPred) : ∀ c₀ : ℕ, ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → AbelianHeightsNs136)
      (E : τ → ℕ) (U : ℝ),
    CoreArithmeticStruct188 ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.ConvexMeasureNs1206 sc (2 ^ E α) ((P α).convex_measure_eq_lem_2594 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.ConvexMeasureNs1206 sc Q ((P α).convex_measure_eq_lem_2594 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : ZmodLogZmodStruct w sc (2 ^ (5 * sc.n)) ((P α).convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ' := by
  intro c₀
  obtain ⟨h_step_hyp_24850, hR⟩ := log_exists_lem_58 c₀
  obtain ⟨h_step_hyp_53090, hL⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.log_exp_le_lem_186 hH
  refine ⟨max h_step_hyp_24850 h_step_hyp_53090, fun ce hce => ?_⟩
  obtain ⟨matrixDef_284, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_hyp_1054⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max matrixDef_284 cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have h_lt_hyp_436 : matrixDef_284 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_mem_hyp_1532 : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_hyp_50880 : 0 < η := hN.step.coeff_eq_lem_930
  have h_le_hyp_12562 : η ≤ 1 / 10000 := hN.step.convex_measure_le_lem_2342
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.prime_val_lt_lem_2.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc :=
    (hcR c h_lt_hyp_436 Θ B x w sc h η n m τ M N e P E U infPlaceFinPlaceDiscrDef h_step_hyp_50880 (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hN.step.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hN.step.pow_le
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)).trans h_eq_hyp_7168
  have prop_fld_1586 : 100 * Θ ≤ sc.T := by nlinarith
  have h_eq_hyp_5222 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact h_eq_hyp_7168) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have h_le_hyp_3958 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
      rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.computable_exists_lem_38 p0 hp0).1.trans (sc.computable_exists_lem_38 p0 hp0).2
  have h_le_hyp_4734 : sc.T ≤ h * sc.T := by nlinarith
  have h_le_hyp_9384 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := h_le_hyp_4734.trans (h_le_hyp_9384.trans (hN.prime_val_lt_lem_2.convex_measure_le_lem_1784.trans h_le_hyp_11400))
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith
  have h_le_hyp_9990 : 0 < h * sc.T := by linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have h_log_le_hyp_530 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_log_le_hyp_492 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 h_le_hyp_4734
  have h_step_hyp_14410 := hN.step.hT
  have h_step_hyp_25244 : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have matrix_linear_eq_lem_662 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← matrix_linear_eq_lem_662]
    exact Real.log_le_log (by norm_num) (by linarith)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_hyp_15186 := hN.step.coreArithmeticDef_1150
  have h_log_le_hyp_46 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_hyp_25244 core_arithmetic_le_lem_1142
  have h_not_hyp_86 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have h_log_le_hyp_732 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.log_fld
  have h_le_hyp_10988 : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at h_le_hyp_10988
  have h_log_le_hyp_452 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_le_hyp_10988 (h_log_le_hyp_530.trans h_log_le_hyp_492)
  have h_le_hyp_3520 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_hyp_1532
  have h_log_le_hyp_232 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right h_le_hyp_3520 h_log_le_hyp_530).trans (mul_le_mul_of_nonneg_left h_log_le_hyp_492 (by positivity))
  have h_log_le_hyp_1164 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left h_log_le_hyp_492 (by positivity)
  have diff_on_diff_exists_lem_8 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have h_step_hyp_1750 : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.prop_fld_1882 α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_le_hyp_8260 : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.submodule_le_lem_128 α
    nlinarith [hN.log_le_fld_84]
  have hU := hN.combinatorics_graph_le_lem_2790
  have matrix_linear_eq_lem_5150 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_le_hyp_12562 h3.le]
  have h_log_le_hyp_496 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_le_hyp_30 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have schemes_curves_mem_lem_272 : ((logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [logDef_38]; exact Int.ceil_lt_add_one _
  have h_le_hyp_3308 : Real.log 1.8 / η ≤ ((logDef_38 η : ℤ) : ℝ) := by rw [logDef_38]; exact Int.le_ceil _
  have h_eq_hyp_3694 : ((logDef_38 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right schemes_curves_mem_lem_272 h_step_hyp_50880
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < ((logDef_38 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_le_hyp_496 h_step_hyp_50880) h_le_hyp_3308
  have h_le_hyp_2536 : (0 : ℤ) ≤ logDef_38 η := by
    have : (0 : ℤ) < logDef_38 η := by exact_mod_cast h_lt_hyp_660
    omega
  have h_exp_hyp_114 : Real.exp (((logDef_38 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((logDef_38 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_eq_hyp_3694
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_hyp_464 : ((logDef_38 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_hyp_50880.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.combinatorics_graph_le_lem_680
  have hsup := h_mem_hyp_1054 c h_mem_hyp_1532 B x w sc h η m 0 (logDef_38 η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.prime_val_lt_lem_2 h_step_hyp_56632 h_step_hyp_50880 (by linarith) h_le_hyp_2536
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.prime_val_lt_lem_2.prop_fld_1580)
    (h_exp_hyp_114.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := h_step_hyp_1750 α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.prop_fld_2204
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_mem_hyp_1610 : Real.log 5 ≤ 3 * Real.log 2 := by
    have witt_subspace_eq_lem_2668 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← witt_subspace_eq_lem_2668]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_log_le_hyp_138 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.combinatorics_graph_le_lem_680
  have h_log_le_hyp_730 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' h_mem_hyp_1610 h_log_le_hyp_138 core_arithmetic_le_lem_1142
  have h_log_le_hyp_1124 : 0 ≤ Real.log (h * sc.T) := h_log_le_hyp_530.trans h_log_le_hyp_492
  have h_le_hyp_14284 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) h_log_le_hyp_1124
  have h_le_hyp_1810 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg core_arithmetic_le_lem_1142 (by linarith)
  have h_step_hyp_48772 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have h_log_le_hyp_486 : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left h_mem_hyp_1610 core_arithmetic_le_lem_1142
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos h_le_hyp_9990 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_le_hyp_15228 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos val_fld_2864 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have matrix_linear_eq_lem_13028 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [diff_on_diff_exists_lem_8, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_log_le_hyp_730, h_log_le_hyp_232, h_log_le_hyp_732, h_not_hyp_86]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [diff_on_diff_exists_lem_8, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_step_hyp_48772, prop_fld_1586, h_le_hyp_4388]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ h_step_hyp_9322 h_le_hyp_5894 => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.prop_fld_446 α)).1 (2 ^ E α) ?_ ?_
    · rw [diff_on_diff_exists_lem_8]; exact hlo α
    · rw [diff_on_diff_exists_lem_8]; linarith [h_le_hyp_8260 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [diff_on_diff_exists_lem_8]
    push_cast
    linarith [h_le_hyp_8260 α, hN.log_le_fld_84]
  · have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_step_hyp_56588 : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_step_hyp_9322)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log h_lt_hyp_742 (by rw [pow_add]; exact_mod_cast h_le_hyp_5894)
    rw [diff_on_diff_exists_lem_8] at h_step_hyp_56588 hhi
    push_cast at h_step_hyp_56588 hhi
    refine (hsup (P α) (hN.prop_fld_446 α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [h_le_hyp_8260 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h_le_hyp_15228 (by positivity)
  · rw [diff_on_diff_exists_lem_8]; push_cast; linarith [h_step_hyp_1750 α]
  · rw [diff_on_diff_exists_lem_8]; push_cast; linarith [h_le_hyp_8260 α]
  · rw [diff_on_diff_exists_lem_8]; push_cast; linarith [h_le_hyp_8260 α]
  · rw [diff_on_diff_exists_lem_8]; linarith [h_le_hyp_8260 α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_log_le_hyp_486, h_log_le_hyp_1164, h_log_le_hyp_452, h_log_le_hyp_732, h_not_hyp_86, h_le_hyp_14284, h_log_le_hyp_1124]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_step_hyp_1750 α, h_log_le_hyp_46, h_log_le_hyp_452, h_le_hyp_14284, h_log_le_hyp_1124, h_le_hyp_1810]
  · exact (hsup (P α) (hN.prop_fld_446 α)).2 (2 ^ (5 * sc.n)) matrix_linear_eq_lem_13028 hz2

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
