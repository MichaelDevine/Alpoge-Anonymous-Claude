module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs290AbsLe1054
public import Proofs.CoreArithmetic.CoreArithmeticNs130ExpLeLog
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.ConvexMeasureNs890

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs130

theorem core_arithmetic_le_lem_3414 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem core_arithmetic_le_lem_6478 {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk h_le_hyp_6660
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem core_arithmetic_le_lem_2940 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (val_fld_2864 : 0 < T) {k c : ℕ} (h_cont_hyp_248 : 1000 * k ≤ c) (h_mem_hyp_1064 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 val_fld_2864.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) h_mem_hyp_1064

theorem log_le_lem_508 {T T' Θ : ℝ} {e m : ℕ} (val_fld_2864 : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (h_le_hyp_6188 : (m : ℝ) ≤ Θ)
    (h_log_height_hyp_12 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have h_le_hyp_6660 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) h_le_hyp_6188
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul h_le_hyp_6188 h_log_le_hyp_354 (Real.log_nonneg (by norm_num)) h_le_hyp_6660
  push_cast
  linarith

theorem log_le_lem_1250 {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (h_log_le_hyp_1004 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (h_log_le_hyp_1030 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (h_eq_hyp_322 : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_24474 : 0 ≤ (k : ℝ) * Θ := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_6660
  have h_le_hyp_6090 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have h_log_hyp_234 : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have polynomial_rings_eq_lem_1442 : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_le_hyp_6090)
  have h_mem_hyp_2086 : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log h_mem_hyp_2086 h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem log_le_lem_356 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ),
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AnalyticZeroFree.sumIntegralDef sc.n (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420)
          fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0)
        (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420)
          fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.ConvexMeasureNs1206 sc q (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420)
          fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := CoreArithmeticNs130.log_le_lem_786 0 (max cF C)
  refine ⟨max cont_deriv_norm_eq_lem_4 (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R hS i₀ hi₀ e he
  have h_step_hyp_41072 : cont_deriv_norm_eq_lem_4 ≤ c := le_trans (le_max_left _ _) hc
  have h_eq_hyp_5226 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have h_le_hyp_6660 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_le_hyp_4388
  have h_mem_hyp_1064 : Θ ^ c ≤ sc.T := hS.prop_fld_1952
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.prop_fld_194 hS.prime_val_lt_lem_2.inj_le_lem_42)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_eq_hyp_3768 := CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx h_step_hyp_41072 hS.prime_val_lt_lem_2
  have h_le_hyp_15376 : Θ ^ cont_deriv_norm_eq_lem_4 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 h_step_hyp_41072) h_mem_hyp_1064
  have h_step_hyp_17040 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this h_step_hyp_17040
    linarith
  obtain ⟨h_step_hyp_6722, h_eq_hyp_6304, h_mem_hyp_2032⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420 h_eq_hyp_3768 (Nat.zero_le _) hS.polynomial_rings_exists_lem_300 h_le_hyp_4388
    h_le_hyp_15376 hS.prop_fld_134 hi₀' hS.log_eq_fld_2
  obtain ⟨hst, h_exists_hyp_350, h1b, hsupp⟩ := ConvexMeasureNs290.convex_measure_mem_of_log_lem hS.hh hS.hη hS.val_fld_128 hS.combinatorics_graph_le_lem_680 i₀ val_fld_1420 hS.log_eq_fld_2
  have h_le_hyp_2972 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β := (one_le_pow₀ val_fld_5822).trans h_eq_hyp_6304.2.2.1
  have h_step_hyp_57952 : (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := h_le_hyp_2972.trans h_step_hyp_57952
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    exact h7.trans (sc.computable_exists_lem_38 P hP).2
  have h_mem_hyp_2608 : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) h_step_hyp_11512
  have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le h_mem_hyp_2608]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h_step_hyp_11512
  have h_le_hyp_1174 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_log_hyp_74 (Nat.cast_nonneg sc.n)
    linarith [hS.log_le_fld_36]
  have h_step_hyp_36492 : Real.log h ≤ Θ := by
    have h_mem_hyp_2814 : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) val_fld_5822
    exact (Real.log_le_log hS.hh h_mem_hyp_2814).trans hS.log_le_fld_6
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have h_mem_hyp_2814 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
    exact (Real.log_le_log val_fld_2864 h_mem_hyp_2814).trans hS.log_le_fld_6
  have h_step_hyp_9926 : AnalyticZeroFree.sumIntegralDef sc.n (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) (Full.IsSumLtPred18 (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) fun i => if i ∈ ConvexMeasureNs440.IsLogLePred60 η i₀ val_fld_1420 then m else 0) ≤ sc.T := by
    have h_step_hyp_39882 : (1 : ℝ) ≤ 3 * h := by linarith
    refine (AnalyticZeroFree.log_le_of_measurable_lem_4 hst.1 h1b h_step_hyp_39882 fun j μ coeff_ne_zero_of_val_lem =>
      ⟨lt_of_le_of_lt h_le_hyp_2972 (hsupp j μ coeff_ne_zero_of_val_lem).1, (hsupp j μ coeff_ne_zero_of_val_lem).2⟩).trans ?_
    have h_log_le_hyp_540 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have h_log_le_hyp_354 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * h) := Real.log_nonneg h_step_hyp_39882
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul h_le_hyp_1174 (by rw [h_log_le_hyp_540]; linarith) h_ne_zero_hyp_608 h_le_hyp_6660.le
      _ ≤ Θ ^ 3 := core_arithmetic_le_lem_3414 h_le_hyp_4388
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
      _ ≤ sc.T := h_mem_hyp_1064
  have h_eq_hyp_322 : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (core_arithmetic_le_lem_6478 h_le_hyp_4388 cF).trans (core_arithmetic_le_lem_2940 h_le_hyp_10286 val_fld_2864 (by omega) h_mem_hyp_1064)
  have h_step_hyp_49958 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs1248, h_step_hyp_21066⟩ : ∃ MatrixLinearNs1248 : ℝ, MatrixLinearNs1248 = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [h_step_hyp_60346]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := hS.prop_fld_2256
  have h_log_le_hyp_1004 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := h_step_hyp_60346 ▸ log_le_lem_508 val_fld_2864 he h_le_hyp_6188 h_log_height_hyp_12
  have h_log_le_hyp_1030 : Real.log MatrixLinearNs1248 ≤ ((cF : ℝ) + 1) * Θ := by
    rw [h_step_hyp_21066, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.log_le_fld_36
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.log_le_fld_6 (Nat.cast_nonneg _)
    linarith
  have h_le_hyp_6090 : 1 ≤ max A MatrixLinearNs1248 := hA1.trans (le_max_left _ _)
  have polynomial_rings_eq_lem_1442 : 0 < ⌈max A MatrixLinearNs1248⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_le_hyp_6090)
  have h_step_hyp_52346 : NeZero ⌈max A MatrixLinearNs1248⌉₊ := ⟨polynomial_rings_eq_lem_1442.ne'⟩
  have h_log_hyp_70 : Real.log ⌈max A MatrixLinearNs1248⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    log_le_lem_1250 hA1 h_le_hyp_4388 h_log_le_hyp_1004 h_log_le_hyp_1030 h_eq_hyp_322
  refine ⟨h_step_hyp_9926, ⌈max A MatrixLinearNs1248⌉₊, h_step_hyp_52346, ?_, h_log_hyp_70, ?_⟩
  · rw [← h_step_hyp_60346]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have h_le_hyp_5008 : (1 : ℝ) ≤ (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T := by nlinarith
    have h_le_hyp_14178 : ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ h_le_hyp_5008 (le_max_left cF C)).trans h_mem_hyp_2032
    have h_step_hyp_10548 : sc.Y ^ sc.n * ((coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420).β * sc.T) ^ cF ≤ ⌈max A MatrixLinearNs1248⌉₊ := by
      refine le_trans ?_ ((le_max_right A MatrixLinearNs1248).trans (Nat.le_ceil _))
      rw [h_step_hyp_21066]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h_step_hyp_57952 val_fld_2864.le) cF) (by positivity)
    exact hF w sc (coreArithmeticDef_1666 h η hS.hh hS.hη hS.val_fld_128 i₀ val_fld_1420) (AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716   h_eq_hyp_6304 (le_max_left cF C))
      h_le_hyp_14178 hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178 h_step_hyp_6722.1.2 _ _ hst h_exists_hyp_350 h1b h_step_hyp_10548
      (h_log_hyp_70.trans (le_trans (by linarith [Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)])    h_step_hyp_49958))

end ArtinDedekindLSeries.Base.ConvexMeasureNs890
