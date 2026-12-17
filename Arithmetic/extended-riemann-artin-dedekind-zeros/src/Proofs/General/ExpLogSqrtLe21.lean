module

public import Proofs.Finset.ExpLogNnrealDefs
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodLogEq2
public import Proofs.Measure.MeasurePrimeExpLe2
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Finset.LogFinsetCardNonempty

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.ExpLogNs43

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

set_option maxHeartbeats 800000 in
theorem log_sqrt_le_lem_38 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → aux_sym_2427) (U : ℝ),
    AuxNs819.LogCardStruct2 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : AuxStruct23 w sc h η P (fun _ => 2 ^ e) D R o ε,
      aux_sym_7357.AuxNs6750 sc (fun α => (P α).aux_sym_3831 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : AuxStruct23 w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = auxDef_7160 N s.y ∧
      aux_sym_7357.AuxNs6750 sc (fun p : Fin N × τ => (P p.2).aux_sym_3831 h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, aux_sym_10576⟩ := aux_sym_5838.log_sqrt_le_lem_4
  obtain ⟨h_step_22002, aux_sym_7051⟩ := AuxNs819.log_le_lem_732 0
  obtain ⟨h_step_35748, aux_sym_7103⟩ := aux_sym_5838.exp_log_le_lem_124 hH
  refine ⟨max (max h_step_22002 h_step_35748) cm, fun ce hce => ?_⟩
  obtain ⟨aux_sym_2847, h_step_4350⟩ := aux_sym_7051 ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, h_step_26533⟩ := aux_sym_7103 ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have h_step_6859 : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max aux_sym_2847 cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : aux_sym_2847 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have h_step_13127 : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have h_step_55273 : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_step_22190 h_step_12408 h_step_11209 h_step_6475 h_step_52891 hε0 aux_sym_3785 aux_sym_6035 hU s h_step_46904
  have hst := hN.step
  have aux_sym_7598 := hN.aux_sym_4392
  have h_step_16016 : (100 : ℝ) ≤ Θ := hst.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_45051 : 0 < η := hst.aux_sym_10092
  have h_step_45079 : η ≤ 1 / 10000 := hst.aux_sym_6187
  have h_step_6786 : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hh : sc.T ^ c ≤ h := aux_sym_7598.fld_2143
  have h_step_12380 : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_23650 : 1 ≤ h := by linarith
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_19523 : sc.T ≤ h * sc.T := by nlinarith
  have h_step_38794 : h ≤ h * sc.T := by nlinarith
  have h_step_17128 : 1 ≤ h * sc.T := by linarith
  have h_step_35652 : 0 < h * sc.T := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_40756 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 h_step_19523
  have h_step_53138 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have h_step_35979 : Real.log sc.T ≤ Θ := h_step_40756.trans h_step_53138
  have h_step_33416 : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := aux_sym_7598.aux_sym_4805
    have h2 := AuxStruct286.aux_le_lem_5434 sc
    linarith
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_45105 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_step_25390 : 2 ≤ Real.log sc.Y := h_step_45105.trans (Real.log_le_log aux_sym_4786 hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.fld_2754
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.aux_sym_2600
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_step_754 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.log_fld_9
  have h_step_18985 : (cS : ℝ) ≤ c := by exact_mod_cast h_step_13127
  have h_step_40651 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul h_step_18985 h_step_40756 h_step_14704 (Nat.cast_nonneg c)
  have h_step_55190 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.aux_sym_4386
  have h_step_41799 : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_25390 aux_sym_1930
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ h_step_36657 h_step_55273).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_step_23845 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg h_step_23845 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_37202 : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_5398 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left h_step_37202 (Real.sqrt_nonneg sc.T)
    linarith
  have h_step_8675 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_step_7507 : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left h_step_8675 h_step_23845
    linarith
  have h_step_35800 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_2971 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_step_36657 (by omega)
  have h_step_34892 : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_step_36657 (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg h_step_23845 _)
    linarith
  have h_step_27386 : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) h_step_23845
  have h_step_32406 : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have h_step_22632 : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right h_step_32406 h_step_23845
    have h2 := mul_le_mul_of_nonneg_left h_step_16016 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have h_step_52940 : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have h_step_19485 : Θ ^ 25 ≤ (N : ℝ) := hN.aux_sym_3267
  have h_step_18760 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ h_step_36657
  have hN1 : (1 : ℝ) ≤ N := h_step_18760.trans h_step_19485
  have h_step_3412 : 1 ≤ N := by exact_mod_cast hN1
  have h_step_38920 : (N : ℝ) ≤ sc.T := hN.aux_sym_9794.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have h_step_36714 : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ h_step_12408 h_step_11209 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ h_step_36657 (by norm_num)
    linarith
  have aux_sym_8951 : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) h_step_49552 5
  have h_step_3816 : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_2924 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have h_step_45173 : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left h_step_2924 h_step_35652.le
    nlinarith
  have h_step_48966 : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans h_step_45173
  have h_step_16228 : η⁻¹ ≤ Θ := hst.eta
  have aux_sym_4200 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_step_45079 h3.le]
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
  obtain ⟨aux_sym_4140, -, -, rat⟩ := h_step_4350 c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U aux_sym_8602 h_step_45051 (by linarith) hN
  have h_step_20083 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have h_step_6462 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have h_step_55218 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_29993 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := h_step_55218.trans h_step_5398
  have sup := h_step_26533 c h_step_13127 B x w sc h η m 0 (AuxNs5455.logDef_54 η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) aux_sym_7598 aux_sym_4140 h_step_45051 (by linarith) h_step_9280
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact aux_sym_7598.fld_2017)
    (h_step_39658.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo h_step_29993
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.fld_2372 α₀
  have h_step_7720 : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos h_step_33655 _) (pow_pos h_step_35652 _)) hE
    rw [Real.log_mul (pow_pos h_step_33655 _).ne' (pow_pos h_step_35652 _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_21979 : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' h_step_6462).trans (mul_le_mul_of_nonneg_left h_step_20083 aux_sym_1930)
  have h_step_15469 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.log_fld_63
  have h_step_11678 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.aux_sym_9825
  have aux_sym_7719 : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [aux_sym_7598.aux_sym_3761]; exact inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 h_step_6859)
  have h_step_14260 : aux_sym_1607 s.y ≤ R + o + 1 := (AuxNs5984.aux_le_lem_6835 h_step_12408 h_step_6475 s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have h_step_15378 : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left h_step_35979 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', h_step_53602, hab⟩ := aux_sym_10576 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := AuxNs5455.logDef_54 η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (h_step_27043 := 1 / sc.T) N
    (ν := R + o + 1) aux_sym_4140 aux_sym_7719 sup hN.fld_615
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) h_step_36657 h_step_22632 rat hRT h_step_52940 h_step_48966
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    h_step_15378 (by linarith) h_step_55218 h_step_3412 h_step_38920 h_step_45173 h_step_36714 (by linarith) hσ1 s h_step_14260
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg aux_sym_4786.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg aux_sym_4786.le 6)
      linarith
    linarith
  have h_step_6791 : o ≤ 1 := h_step_52891.trans (Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 h_step_35979 h_step_14704 (by positivity)
    have aux_sym_10106 := mul_le_mul_of_nonneg_left h_step_8675 (pow_nonneg h_step_23845 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := aux_sym_5838.AuxStruct23.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ h_step_46904
  have aux_sym_1384 : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [aux_sym_1384] at hab'
  refine ⟨s'', by rw [hs'', h_step_53602], ?_⟩
  rw [hs'']
  exact hab'

end aux_sym_10207.AuxNs259.AuxNs1388.ExpLogNs43
