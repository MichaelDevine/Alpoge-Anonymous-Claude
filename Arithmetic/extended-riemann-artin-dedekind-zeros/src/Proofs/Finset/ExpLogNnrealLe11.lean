module

public import Proofs.Finset.ExpLogNnrealDefs
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasurePrimeExpLe2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

set_option maxHeartbeats 800000 in
theorem log_le_lem_40 (hH : expNnrealDef_4) : ∀ c₀ : ℕ, ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → aux_sym_2427)
      (E : τ → ℕ) (U : ℝ),
    LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U →
    (∀ α, Nonempty (w.AuxNs3805 sc (2 ^ E α) ((P α).aux_sym_3831 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * (h * sc.T) ^ c₀ ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) + e * Real.log 2 ≤ sc.T / 2) ∧
      (∀ α (Q : ℕ) [NeZero Q], 2 ^ (E α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (E α + 2 * sc.n) * 2 ^ E α →
        Nonempty (w.AuxNs3805 sc Q ((P α).aux_sym_3831 h η))) ∧
      (∀ α, ((2 ^ E α : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T ∧
        Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α, Real.log ((2 ^ E α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ 2 ^ (5 * sc.n) ∧
      (∀ α, (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c₀) ≤ 2 ^ E α) ∧
      ∀ α, ∃ ζ' : ZmodDistLogStruct2 w sc (2 ^ (5 * sc.n)) ((P α).aux_sym_3831 h η), aux_sym_7357.ZmodNnrealStruct ζ' := by
  intro c₀
  obtain ⟨h_step_22002, hR⟩ := log_le_lem_732 c₀
  obtain ⟨h_step_47002, hL⟩ := aux_sym_10207.aux_sym_5838.exp_log_le_lem_124 hH
  refine ⟨max h_step_22002 h_step_47002, fun ce hce => ?_⟩
  obtain ⟨aux_sym_2847, hcR⟩ := hR ce (le_of_max_le_left hce)
  obtain ⟨cS, h_step_13127⟩ := hL ce (le_of_max_le_right hce)
  refine ⟨max (max aux_sym_2847 cS) (2 * c₀ + 3000), ?_⟩
  intro c hc Θ B x w sc h η n m τ _ M N e P E U hN
  have h_step_11091 : aux_sym_2847 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_step_18985 : cS ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc0 : 2 * c₀ + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_45051 : 0 < η := hN.step.aux_sym_10092
  have h_step_45079 : η ≤ 1 / 10000 := hN.step.aux_sym_6187
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hN.aux_sym_4392.fld_2143
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc :=
    (hcR c h_step_11091 Θ B x w sc h η n m τ M N e P E U aux_sym_8602 h_step_45051 (by linarith) hN).1
  have hn := hN.n_eq
  subst hn
  have hc1 : 1 ≤ c := by omega
  have h_step_16016 : (100 : ℝ) ≤ Θ := hN.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ 3000 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans hN.step.pow_le
  have h_step_8675 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by norm_num)).trans h_step_41210
  have aux_sym_7601 : 100 * Θ ≤ sc.T := by nlinarith
  have h_step_30238 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ 1000) ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((1000 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact h_step_41210) (by positivity)
      _ = sc.T ^ (1 / 1000 : ℝ) := by norm_num
  have h_step_14468 : 10000 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_step_40926 : sc.lo ≤ sc.Y := by
    obtain ⟨p0, hp0⟩ : sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have h1 := sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.aux_sym_7862 p0 hp0).1.trans (sc.aux_sym_7862 p0 hp0).2
  have h_step_17128 : sc.T ≤ h * sc.T := by nlinarith
  have h_step_33416 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTY : sc.T ≤ sc.Y := h_step_17128.trans (h_step_33416.trans (hN.aux_sym_4392.aux_sym_4805.trans h_step_40926))
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_35652 : 0 < h * sc.T := by linarith
  have aux_sym_7560 := Real.log_two_gt_d9
  have h_step_24669 := Real.log_two_lt_d9
  have h_step_26730 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_step_24923 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log aux_sym_4786 h_step_17128
  have h_step_12701 := hN.step.hT
  have h_step_22339 : 2 * Real.log 2 ≤ Real.log sc.Y := by
    have aux_sym_755 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [← aux_sym_755]
    exact Real.log_le_log (by norm_num) (by linarith)
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_55190 := hN.step.aux_sym_4386
  have h_step_2599 : (sc.n : ℝ) * (2 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_step_22339 aux_sym_1930
  have h_step_20725 : (sc.n : ℝ) ≤ 2 * (sc.n * Real.log 2) := by nlinarith
  have h_step_36509 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := hN.log_fld_9
  have h_step_39290 : ((2 * c₀ + 3000 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc0
  push_cast at h_step_39290
  have h_step_22802 : (2 * c₀ + 3000 : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_step_39290 (h_step_26730.trans h_step_24923)
  have h_step_12778 : (cS : ℝ) ≤ c := by exact_mod_cast h_step_18985
  have h_step_11909 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    (mul_le_mul_of_nonneg_right h_step_12778 h_step_26730).trans (mul_le_mul_of_nonneg_left h_step_24923 (by positivity))
  have h_step_53086 : (c₀ : ℝ) * Real.log sc.T ≤ c₀ * Real.log (h * sc.T) :=
    mul_le_mul_of_nonneg_left h_step_24923 (by positivity)
  have aux_sym_5417 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  have h_step_1517 : ∀ α, 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ E α * Real.log 2 := by
    intro α
    have h1 := Real.log_le_log (by positivity) (hN.fld_2372 α)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h_step_29637 : ∀ α, (E α : ℝ) * Real.log 2 ≤ Θ := by
    intro α
    have h1 : (E α : ℝ) ≤ e := by exact_mod_cast hN.aux_sym_5133 α
    nlinarith [hN.log_fld_63]
  have hU := hN.aux_sym_9825
  have aux_sym_4200 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right h_step_45079 h3.le]
  have h_step_25110 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_step_1865 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have aux_sym_6640 : ((logDef_54 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [logDef_54]; exact Int.ceil_lt_add_one _
  have h_step_12079 : Real.log 1.8 / η ≤ ((logDef_54 η : ℤ) : ℝ) := by rw [logDef_54]; exact Int.le_ceil _
  have h_step_20961 : ((logDef_54 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right aux_sym_6640 h_step_45051
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_step_17142 : (0 : ℝ) < ((logDef_54 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_step_25110 h_step_45051) h_step_12079
  have h_step_9280 : (0 : ℤ) ≤ logDef_54 η := by
    have : (0 : ℤ) < logDef_54 η := by exact_mod_cast h_step_17142
    omega
  have h_step_39658 : Real.exp (((logDef_54 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((logDef_54 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_step_20961
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_step_1651 : ((logDef_54 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h_step_45051.le) (by linarith)
    linarith [hN.step.eta]
  have hm : m ≤ sc.n := by exact_mod_cast hN.aux_sym_2600
  have hsup := h_step_13127 c h_step_18985 B x w sc h η m 0 (logDef_54 η)
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hN.aux_sym_4392 h_step_50137 h_step_45051 (by linarith) h_step_9280
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hN.aux_sym_4392.fld_2017)
    (h_step_39658.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm le_rfl le_rfl
  have hlo : ∀ α, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ E α * Real.log 2 := by
    intro α
    have h1 := h_step_1517 α
    have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hN.step.fld_2754
    have h2 : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 3 * sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_step_20083 : Real.log 5 ≤ 3 * Real.log 2 := by
    have aux_sym_8291 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← aux_sym_8291]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h_step_6462 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hm' : (m : ℝ) ≤ sc.n := hN.aux_sym_2600
  have h_step_36248 : (m : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) :=
    mul_le_mul hm' h_step_20083 h_step_6462 aux_sym_1930
  have h_step_51499 : 0 ≤ Real.log (h * sc.T) := h_step_26730.trans h_step_24923
  have h_step_51643 : 0 ≤ (c₀ : ℝ) * Real.log (h * sc.T) := mul_nonneg (by positivity) h_step_51499
  have h_step_6721 : 0 ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg aux_sym_1930 (by linarith)
  have h_step_43168 : 2 * ((sc.n : ℝ) * Real.log 2) ≤ Θ := by linarith
  have h_step_24785 : (sc.n : ℝ) * Real.log 5 ≤ sc.n * (3 * Real.log 2) := mul_le_mul_of_nonneg_left h_step_20083 aux_sym_1930
  have h2n : (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos h_step_35652 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_step_55356 : sc.T ^ 10 ≤ (2 : ℝ) ^ (2 * sc.n) := by
    rw [← Real.log_le_log_iff (pow_pos aux_sym_4786 _) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have aux_sym_10234 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) := by
    rw [aux_sym_5417, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_step_36248, h_step_11909, h_step_36509, h_step_20725]
  have hz2 : Real.log (((2 ^ (5 * sc.n) : ℕ) : ℝ)) ≤ sc.T / 4 := by
    rw [aux_sym_5417, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [h_step_43168, aux_sym_7601, h_step_16016]
  refine ⟨fun α => ?_, fun α => ?_, fun α => ?_, fun α Q _ h_step_8187 h_step_21208 => ?_, fun α => ⟨?_, ?_, ?_, ?_⟩,
    fun α => ?_, ?_, fun α => ?_, fun α => ?_⟩
  ·
    refine (hsup (P α) (hN.fld_615 α)).1 (2 ^ E α) ?_ ?_
    · rw [aux_sym_5417]; exact hlo α
    · rw [aux_sym_5417]; linarith [h_step_29637 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h2n (by positivity)
  · rw [aux_sym_5417]
    push_cast
    linarith [h_step_29637 α, hN.log_fld_63]
  · have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_step_50089 : Real.log ((2 ^ (E α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast h_step_8187)
    have hhi : Real.log Q ≤ Real.log  ((2 ^ (E α + 2 * sc.n + E α) : ℕ) : ℝ) :=
      Real.log_le_log h_step_18664 (by rw [pow_add]; exact_mod_cast h_step_21208)
    rw [aux_sym_5417] at h_step_50089 hhi
    push_cast at h_step_50089 hhi
    refine (hsup (P α) (hN.fld_615 α)).1 Q ?_ ?_
    · linarith [hlo α]
    · linarith [h_step_29637 α]
  · push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h_step_55356 (by positivity)
  · rw [aux_sym_5417]; push_cast; linarith [h_step_1517 α]
  · rw [aux_sym_5417]; push_cast; linarith [h_step_29637 α]
  · rw [aux_sym_5417]; push_cast; linarith [h_step_29637 α]
  · rw [aux_sym_5417]; linarith [h_step_29637 α]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_step_24785, h_step_53086, h_step_22802, h_step_36509, h_step_20725, h_step_51643, h_step_51499]
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h_step_1517 α, h_step_2599, h_step_22802, h_step_51643, h_step_51499, h_step_6721]
  · exact (hsup (P α) (hN.fld_615 α)).2 (2 ^ (5 * sc.n)) aux_sym_10234 hz2

end aux_sym_10207.AuxNs259.AuxNs819
