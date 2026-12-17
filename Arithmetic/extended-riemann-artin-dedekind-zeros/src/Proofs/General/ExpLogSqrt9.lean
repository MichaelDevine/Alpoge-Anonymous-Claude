module
public import Proofs.Measure.MeasureLogSqrtDefs
public import Proofs.General.LogNnrealLe3
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureExpLog2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

namespace ExpLogNs

theorem aux_lem_15049 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc h_step_7029 : ℝ} (hz : h_step_7029 ≤ zc) (hS : AuxNs2680 w sc h η m k₀ k₁ lo U h_step_7029) :
    AuxNs2680 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem exp_log_le_lem_67 {ce c C₀ : ℕ} {B x h_step_41925 Θ : ℝ} {sc : AuxStruct286} {h η : ℝ} {M : ℕ}
    (s : AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have h_step_16016 := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have h_step_7507 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have aux_sym_2979 : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_16016 3
    norm_num at h1
    linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ aux_sym_9572).trans s.aux_sym_4392.fld_2143
  have h_step_45105 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_step_53398 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log aux_sym_4786 hTY
  have h_step_2454 : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.log_fld_44, mul_le_mul_of_nonneg_left h1 hc0]
  have aux_sym_4200 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.aux_sym_6187
    have h_step_45051 := s.fld_2681
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨h_step_7507, hh, h_step_45105, h_step_53398, h_step_2454, aux_sym_4200⟩

end ExpLogNs

open ExpLogNs

theorem exp_log_le_lem_86 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ}
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_step_41925 → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    AuxNs2680 w sc h η m k₀ (logDef_79 η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_step_17228, hF⟩ := aux_le_lem_7664 1
  obtain ⟨h_step_47002, hL⟩ := aux_sym_5838.aux_sym_8401 hH
  refine ⟨max h_step_17228 h_step_47002, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_step_13127⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_step_34473, h_step_18985, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_step_41925 Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨h_step_50137, -, h_step_19523, h_step_33684, h_step_40926, -⟩ := hcF hx (AuxNs3481.mono hx h_step_34473 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_step_19523.trans (h_step_33684.trans h_step_40926)
  obtain ⟨h_step_7507, hh, h_step_45105, h_step_53398, h_step_14040, aux_sym_4200⟩ := exp_log_le_lem_67 s hc3 hTY
  have h_step_16016 := s.step.ge
  have h_step_5602 := s.fld_583
  have h_step_45051 := s.fld_2681
  have h_step_25833 : η ≠ 0 := h_step_45051.ne'
  have h_step_16228 := s.step.eta
  have h_step_45079 := s.step.aux_sym_6187
  have h_step_18324 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_step_51689 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have aux_sym_7601 : Θ ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_49552 : 100 ≤ sc.T := by linarith
  have h_step_23607 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.fld_2754
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_step_12778 : (cS : ℝ) ≤ c := by exact_mod_cast h_step_18985
  have h_step_43368 : 2 ≤ Real.log sc.Y := h_step_45105.trans h_step_53398
  have h_step_12946 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_step_12778 (by linarith)) h_step_14040
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have h_step_1663 : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (h_step_5602.trans aux_sym_7601)
  have h_step_23384 : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, h_step_48168, h_step_23624⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h_step_48168)
  have h_step_40633 : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast h_step_23624
    linarith
  have aux_sym_2439 : (0 : ℝ) < q₀ := by linarith
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_33162 := Real.log_two_lt_d9
  have aux_sym_6640 : ((logDef_79 η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [logDef_79]; exact Int.ceil_lt_add_one _
  have h_step_12079 : Real.log 2 / η ≤ ((logDef_79 η : ℤ) : ℝ) := by rw [logDef_79]; exact Int.le_ceil _
  have h_step_20961 : ((logDef_79 η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right aux_sym_6640 h_step_45051
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_step_17142 : (0 : ℝ) < ((logDef_79 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_step_11388 h_step_45051) h_step_12079
  have h_step_9280 : k₀ ≤ logDef_79 η := by
    have : (0 : ℤ) < logDef_79 η := by exact_mod_cast h_step_17142
    omega
  have h_step_39658 : Real.exp (((logDef_79 η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((logDef_79 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_step_20961
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have h_step_7495 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_step_49552
  have h_step_28292 : Real.exp ((logDef_79 η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((logDef_79 η : ℤ) : ℝ) - k₀) * η = ((logDef_79 η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have h_step_54353 : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right h_step_39658 h_step_54353
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left h_step_7495 h_step_54353
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have aux_sym_8602 : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left h_step_1663 (inv_nonneg.mpr aux_sym_8602.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.aux_sym_4392.fld_2550
  have hlen : ((logDef_79 η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr h_step_45051.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_step_16228 (by linarith)
        _ = Θ ^ 2 := by ring
    have h_step_1651 : ((logDef_79 η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_45051.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right h_step_23607 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left h_step_43368 aux_sym_1930
    linarith
  have h_step_29993 : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h_step_17156 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := h_step_17156 ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have h_step_7959 : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log aux_sym_2439 h_step_40633
  have aux_sym_1439 : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left h_step_7959 (Nat.cast_nonneg m)) h_step_12946
  have h_step_42574 : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_step_41162 : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) h_step_23384).trans h_step_53398
  have h_step_29447 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_step_42574
    have h2 := mul_le_mul_of_nonneg_left h_step_41162 aux_sym_1930
    have h3 := mul_le_mul_of_nonneg_left h_step_43368 aux_sym_1930
    linarith
  exact ⟨aux_lem_15049 aux_sym_1439 (h_step_13127 c h_step_18985 B x w sc h η m k₀ (logDef_79 η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.aux_sym_4392 h_step_50137 h_step_45051 (by linarith) h_step_9280 hq (h_step_40633.trans h_step_23384) h_step_28292 h_step_1663 hτ (h_step_39658.trans (by linarith)) hlen
    hm hlo h_step_29993), h_step_29447⟩

theorem log_le_lem_850 (hH : expNnrealDef_4) : ∃ h_step_15061 C₀ : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_41925 Θ : ℝ}
    {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → AuxNs3481 ce c C₀ B x h_step_41925 Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    AuxNs2680 w sc h η m 0 (AuxNs5455.logDef_54 η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_step_17228, hF⟩ := aux_le_lem_7664 1
  obtain ⟨h_step_47002, hL⟩ := aux_sym_5838.exp_log_le_lem_124 hH
  refine ⟨max h_step_17228 h_step_47002, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, h_step_13127⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_step_34473, h_step_18985, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x h_step_41925 Θ w sc h η M m U hx s hm hU
  obtain ⟨h_step_50137, -, h_step_19523, h_step_33684, h_step_40926, -⟩ := hcF hx (AuxNs3481.mono hx h_step_34473 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_step_19523.trans (h_step_33684.trans h_step_40926)
  obtain ⟨h_step_7507, hh, h_step_45105, h_step_53398, h_step_14040, aux_sym_4200⟩ := exp_log_le_lem_67 s hc3 hTY
  have h_step_16016 := s.step.ge
  have h_step_45051 := s.fld_2681
  have h_step_25833 : η ≠ 0 := h_step_45051.ne'
  have h_step_16228 := s.step.eta
  have h_step_45079 := s.step.aux_sym_6187
  have h_step_18324 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_step_51689 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have h_step_23607 : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.fld_2754
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_step_12778 : (cS : ℝ) ≤ c := by exact_mod_cast h_step_18985
  have h_step_43368 : 2 ≤ Real.log sc.Y := h_step_45105.trans h_step_53398
  have h_step_12946 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_step_12778 (by linarith)) h_step_14040
  have h_step_25110 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_step_1865 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have aux_sym_6640 : ((AuxNs5455.logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [AuxNs5455.logDef_54]; exact Int.ceil_lt_add_one _
  have h_step_12079 : Real.log 1.8 / η ≤ ((AuxNs5455.logDef_54 η : ℤ) : ℝ) := by rw [AuxNs5455.logDef_54]; exact Int.le_ceil _
  have h_step_20961 : ((AuxNs5455.logDef_54 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right aux_sym_6640 h_step_45051
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_step_17142 : (0 : ℝ) < ((AuxNs5455.logDef_54 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_step_25110 h_step_45051) h_step_12079
  have h_step_9280 : (0 : ℤ) ≤ AuxNs5455.logDef_54 η := by
    have : (0 : ℤ) < AuxNs5455.logDef_54 η := by exact_mod_cast h_step_17142
    omega
  have h_step_39658 : Real.exp (((AuxNs5455.logDef_54 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((AuxNs5455.logDef_54 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_step_20961
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_step_1651 : ((AuxNs5455.logDef_54 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_45051.le) (by linarith)
    linarith
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have h_step_20083 : Real.log 5 ≤ 3 * Real.log 2 := by
    have aux_sym_8291 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← aux_sym_8291]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_step_6462 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have aux_sym_1439 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_step_6462
    have h2 := mul_le_mul_of_nonneg_left h_step_20083 aux_sym_1930
    have h3 := mul_le_mul_of_nonneg_left aux_sym_7560.le aux_sym_1930
    linarith
  have h_step_29447 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left h_step_24669.le aux_sym_1930
    have h2 := mul_le_mul_of_nonneg_left h_step_43368 aux_sym_1930
    linarith
  exact ⟨aux_lem_15049 aux_sym_1439 (h_step_13127 c h_step_18985 B x w sc h η m 0 (AuxNs5455.logDef_54 η)
    (3 * sc.n * Real.log sc.Y) U s.aux_sym_4392 h_step_50137 h_step_45051 (by linarith) h_step_9280
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.aux_sym_4392.fld_2017)
    (h_step_39658.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right h_step_23607 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left h_step_43368 aux_sym_1930
      linarith) hU), h_step_29447⟩

end aux_sym_10207.AuxNs200.AuxNs1625
