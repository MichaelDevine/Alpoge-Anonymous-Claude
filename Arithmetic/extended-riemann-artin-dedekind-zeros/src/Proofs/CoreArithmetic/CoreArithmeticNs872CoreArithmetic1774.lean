module
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

namespace CoreArithmeticNs280

theorem core_arithmetic_prop_lem_1774 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc h_step_hyp_8004 : ℝ} (hz : h_step_hyp_8004 ≤ zc) (hS : ConvexMeasureNs848 w sc h η m k₀ k₁ lo U h_step_hyp_8004) :
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem log_exp_le_lem_96 {ce c C₀ : ℕ} {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ}
    (s : MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have h_le_hyp_4388 := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_le_hyp_4388
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have val_fld_1694 : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 3
    norm_num at h1
    linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ val_fld_5822).trans s.prime_val_lt_lem_2.prop_fld_1688
  have h_log_le_hyp_964 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_log_le_hyp_1172 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log val_fld_2864 hTY
  have h_log_le_hyp_38 : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log val_fld_2864 (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.log_le_fld_56, mul_le_mul_of_nonneg_left h1 hc0]
  have matrix_linear_eq_lem_5150 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.convex_measure_le_lem_2342
    have h_step_hyp_50880 := s.val_fld_6058
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨h_le_hyp_2042, hh, h_log_le_hyp_964, h_log_le_hyp_1172, h_log_le_hyp_38, matrix_linear_eq_lem_5150⟩

end CoreArithmeticNs280

open CoreArithmeticNs280

theorem log_exp_le_lem_120 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ}
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_hyp_47426 → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ (logDef_50 η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_step_hyp_19470, hF⟩ := core_arithmetic_le_lem_4942 1
  obtain ⟨h_step_hyp_53090, hL⟩ := CoreArithmeticNs2200.abelian_heights_eq_lem_2442 hH
  refine ⟨max h_step_hyp_19470 h_step_hyp_53090, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_hyp_1054⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_step_hyp_39010, h_mem_hyp_1532, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨h_step_hyp_56632, -, h_le_hyp_5430, h_le_hyp_9464, h_le_hyp_11400, -⟩ := hcF hx (MatrixLinearNs1402.mono hx h_step_hyp_39010 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_le_hyp_5430.trans (h_le_hyp_9464.trans h_le_hyp_11400)
  obtain ⟨h_le_hyp_2042, hh, h_log_le_hyp_964, h_log_le_hyp_1172, h_card_hyp_30, matrix_linear_eq_lem_5150⟩ := log_exp_le_lem_96 s hc3 hTY
  have h_le_hyp_4388 := s.step.ge
  have h_le_hyp_1522 := s.prop_fld_430
  have h_step_hyp_50880 := s.val_fld_6058
  have h_lt_hyp_1032 : η ≠ 0 := h_step_hyp_50880.ne'
  have h_le_hyp_4440 := s.step.eta
  have h_le_hyp_12562 := s.step.convex_measure_le_lem_2342
  have h_le_hyp_5096 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_14296 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have prop_fld_1586 : Θ ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_13692 : 100 ≤ sc.T := by linarith
  have h_le_hyp_6596 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.prop_fld_2204
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_le_hyp_3520 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_hyp_1532
  have h_log_le_hyp_910 : 2 ≤ Real.log sc.Y := h_log_le_hyp_964.trans h_log_le_hyp_1172
  have h_log_le_hyp_248 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_le_hyp_3520 (by linarith)) h_card_hyp_30
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have h_le_hyp_470 : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (h_le_hyp_1522.trans prop_fld_1586)
  have h_le_hyp_6532 : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, h_dvd_hyp_224, h_dvd_hyp_110⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h_dvd_hyp_224)
  have h_le_hyp_11334 : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast h_dvd_hyp_110
    linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by linarith
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_lt_hyp_34 := Real.log_two_lt_d9
  have schemes_curves_mem_lem_272 : ((logDef_50 η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [logDef_50]; exact Int.ceil_lt_add_one _
  have h_le_hyp_3308 : Real.log 2 / η ≤ ((logDef_50 η : ℤ) : ℝ) := by rw [logDef_50]; exact Int.le_ceil _
  have h_eq_hyp_3694 : ((logDef_50 η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right schemes_curves_mem_lem_272 h_step_hyp_50880
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < ((logDef_50 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_eq_hyp_6 h_step_hyp_50880) h_le_hyp_3308
  have h_le_hyp_2536 : k₀ ≤ logDef_50 η := by
    have : (0 : ℤ) < logDef_50 η := by exact_mod_cast h_lt_hyp_660
    omega
  have h_exp_hyp_114 : Real.exp (((logDef_50 η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((logDef_50 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_eq_hyp_3694
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have h_step_hyp_8504 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
  have h_eq_hyp_4880 : Real.exp ((logDef_50 η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((logDef_50 η : ℤ) : ℝ) - k₀) * η = ((logDef_50 η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have h_step_hyp_61424 : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right h_exp_hyp_114 h_step_hyp_61424
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_8504 h_step_hyp_61424
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left h_le_hyp_470 (inv_nonneg.mpr infPlaceFinPlaceDiscrDef.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.prime_val_lt_lem_2.prop_fld_2040
  have hlen : ((logDef_50 η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr h_step_hyp_50880.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_le_hyp_4440 (by linarith)
        _ = Θ ^ 2 := by ring
    have h_le_hyp_464 : ((logDef_50 η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_hyp_50880.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_6596 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_910 core_arithmetic_le_lem_1142
    linarith
  have h_le_hyp_8378 : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h_norm_lt_hyp_22 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := h_norm_lt_hyp_22 ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have h_log_hyp_70 : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log polynomial_rings_eq_lem_1442 h_le_hyp_11334
  have deriv_card_coeff_prop_lem : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left h_log_hyp_70 (Nat.cast_nonneg m)) h_log_le_hyp_248
  have h_le_hyp_11854 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_log_hyp_384 : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) h_le_hyp_6532).trans h_log_le_hyp_1172
  have h_mem_hyp_2252 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_le_hyp_11854
    have h2 := mul_le_mul_of_nonneg_left h_log_hyp_384 core_arithmetic_le_lem_1142
    have h3 := mul_le_mul_of_nonneg_left h_log_le_hyp_910 core_arithmetic_le_lem_1142
    linarith
  exact ⟨core_arithmetic_prop_lem_1774 deriv_card_coeff_prop_lem (h_mem_hyp_1054 c h_mem_hyp_1532 B x w sc h η m k₀ (logDef_50 η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.prime_val_lt_lem_2 h_step_hyp_56632 h_step_hyp_50880 (by linarith) h_le_hyp_2536 hq (h_le_hyp_11334.trans h_le_hyp_6532) h_eq_hyp_4880 h_le_hyp_470 hτ (h_exp_hyp_114.trans (by linarith)) hlen
    hm hlo h_le_hyp_8378), h_mem_hyp_2252⟩

theorem log_le_lem_1588 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ}
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    ConvexMeasureNs848 w sc h η m 0 (TensorLiouvilleNs168.logDef_38 η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_step_hyp_19470, hF⟩ := core_arithmetic_le_lem_4942 1
  obtain ⟨h_step_hyp_53090, hL⟩ := CoreArithmeticNs2200.log_exp_le_lem_186 hH
  refine ⟨max h_step_hyp_19470 h_step_hyp_53090, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_mem_hyp_1054⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_step_hyp_39010, h_mem_hyp_1532, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_step_hyp_47426 Θ w sc h η M m U hx s hm hU
  obtain ⟨h_step_hyp_56632, -, h_le_hyp_5430, h_le_hyp_9464, h_le_hyp_11400, -⟩ := hcF hx (MatrixLinearNs1402.mono hx h_step_hyp_39010 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_le_hyp_5430.trans (h_le_hyp_9464.trans h_le_hyp_11400)
  obtain ⟨h_le_hyp_2042, hh, h_log_le_hyp_964, h_log_le_hyp_1172, h_card_hyp_30, matrix_linear_eq_lem_5150⟩ := log_exp_le_lem_96 s hc3 hTY
  have h_le_hyp_4388 := s.step.ge
  have h_step_hyp_50880 := s.val_fld_6058
  have h_lt_hyp_1032 : η ≠ 0 := h_step_hyp_50880.ne'
  have h_le_hyp_4440 := s.step.eta
  have h_le_hyp_12562 := s.step.convex_measure_le_lem_2342
  have h_le_hyp_5096 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_hyp_14296 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have h_le_hyp_6596 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.prop_fld_2204
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_le_hyp_3520 : (cS : ℝ) ≤ c := by exact_mod_cast h_mem_hyp_1532
  have h_log_le_hyp_910 : 2 ≤ Real.log sc.Y := h_log_le_hyp_964.trans h_log_le_hyp_1172
  have h_log_le_hyp_248 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_le_hyp_3520 (by linarith)) h_card_hyp_30
  have h_log_le_hyp_496 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_le_hyp_30 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have schemes_curves_mem_lem_272 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [TensorLiouvilleNs168.logDef_38]; exact Int.ceil_lt_add_one _
  have h_le_hyp_3308 : Real.log 1.8 / η ≤ ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) := by rw [TensorLiouvilleNs168.logDef_38]; exact Int.le_ceil _
  have h_eq_hyp_3694 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right schemes_curves_mem_lem_272 h_step_hyp_50880
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_lt_hyp_660 : (0 : ℝ) < ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_le_hyp_496 h_step_hyp_50880) h_le_hyp_3308
  have h_le_hyp_2536 : (0 : ℤ) ≤ TensorLiouvilleNs168.logDef_38 η := by
    have : (0 : ℤ) < TensorLiouvilleNs168.logDef_38 η := by exact_mod_cast h_lt_hyp_660
    omega
  have h_exp_hyp_114 : Real.exp (((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_eq_hyp_3694
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_le_hyp_464 : ((TensorLiouvilleNs168.logDef_38 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_hyp_50880.le) (by linarith)
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 := Real.log_two_lt_d9
  have h_mem_hyp_1610 : Real.log 5 ≤ 3 * Real.log 2 := by
    have witt_subspace_eq_lem_2668 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← witt_subspace_eq_lem_2668]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_log_le_hyp_138 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have deriv_card_coeff_prop_lem : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_log_le_hyp_138
    have h2 := mul_le_mul_of_nonneg_left h_mem_hyp_1610 core_arithmetic_le_lem_1142
    have h3 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le core_arithmetic_le_lem_1142
    linarith
  have h_mem_hyp_2252 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left h_log_eq_hyp_10.le core_arithmetic_le_lem_1142
    have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_910 core_arithmetic_le_lem_1142
    linarith
  exact ⟨core_arithmetic_prop_lem_1774 deriv_card_coeff_prop_lem (h_mem_hyp_1054 c h_mem_hyp_1532 B x w sc h η m 0 (TensorLiouvilleNs168.logDef_38 η)
    (3 * sc.n * Real.log sc.Y) U s.prime_val_lt_lem_2 h_step_hyp_56632 h_step_hyp_50880 (by linarith) h_le_hyp_2536
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.prime_val_lt_lem_2.prop_fld_1580)
    (h_exp_hyp_114.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right h_le_hyp_6596 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left h_log_le_hyp_910 core_arithmetic_le_lem_1142
      linarith) hU), h_mem_hyp_2252⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
