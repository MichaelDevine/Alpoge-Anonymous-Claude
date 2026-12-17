module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Finset.LogNnrealFinset7
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableExpLogEq
public import Proofs.General.ExpLogNnrealLe17
public import Proofs.General.AuxLemmas1411
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs2827

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs259

theorem aux_le_lem_5234 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 2) ≤ Θ ^ 3 := by
  have h1 : Θ + 2 ≤ Θ ^ 2 := by nlinarith
  calc Θ * (Θ + 2) ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Θ ^ 3 := by ring

theorem aux_le_lem_10166 {Θ : ℝ} (hΘ : 100 ≤ Θ) (k : ℕ) : 40 * ((k : ℝ) + 20) * Θ ≤ Θ ^ (k + 3) := by
  have h1 : (1 : ℝ) + (k : ℝ) * 99 ≤ 100 ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) k
    norm_num at this ⊢
    linarith
  have h2 : (100 : ℝ) ^ k ≤ Θ ^ k := pow_le_pow_left₀ (by norm_num) hΘ k
  have h3 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have hk : 40 * ((k : ℝ) + 20) ≤ 100 ^ k * 10000 := by linarith
  calc 40 * ((k : ℝ) + 20) * Θ ≤ (100 ^ k * 10000) * Θ := mul_le_mul_of_nonneg_right hk h_step_23845
    _ ≤ (Θ ^ k * Θ ^ 2) * Θ := by gcongr
    _ = Θ ^ (k + 3) := by ring

theorem aux_le_lem_4471 {Θ T : ℝ} (hΘ : 1 ≤ Θ) (aux_sym_4786 : 0 < T) {k c : ℕ} (h_step_48542 : 1000 * k ≤ c) (h_step_13241 : Θ ^ c ≤ T) :
    Θ ^ k ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
    show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
  exact le_trans (pow_le_pow_right₀ hΘ (by omega)) h_step_13241

theorem log_le_lem_248 {T T' Θ : ℝ} {e m : ℕ} (aux_sym_4786 : 0 < T) (he : e * Real.log 2 ≤ 9 / 20 * T') (h_step_22233 : (m : ℝ) ≤ Θ)
    (h_step_8625 : Real.log T ≤ Θ) :
    Real.log ((2 ^ e : ℝ) * 3 ^ m * (m + 1) * T ^ 10) ≤ 9 / 20 * T' + 13 * Θ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hm1.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have h_step_17757 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlm : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos hm1
    linarith
  have h_step_23845 : 0 ≤ Θ := le_trans (Nat.cast_nonneg m) h_step_22233
  have h3 : (m : ℝ) * Real.log 3 ≤ Θ * 2 := mul_le_mul h_step_22233 h_step_17757 (Real.log_nonneg (by norm_num)) h_step_23845
  push_cast
  linarith

theorem log_le_lem_672 {A B T' Θ : ℝ} {k : ℕ} (hA1 : 1 ≤ A) (hΘ : 100 ≤ Θ)
    (h_step_46586 : Real.log A ≤ 9 / 20 * T' + 13 * Θ) (h_step_47213 : Real.log B ≤ ((k : ℝ) + 1) * Θ)
    (h_step_2030 : 40 * ((k : ℝ) + 20) * Θ ≤ T') :
    Real.log ⌈max A B⌉₊ ≤ T' / 2 := by
  have h_step_23845 : 0 ≤ Θ := by linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_21676 : 0 ≤ (k : ℝ) * Θ := mul_nonneg aux_sym_6142 h_step_23845
  have h_step_21920 : 1 ≤ max A B := hA1.trans (le_max_left _ _)
  have h_step_24661 : Real.log (max A B) ≤ 9 / 20 * T' + ((k : ℝ) + 20) * Θ := by
    rcases le_total A B with hab | hab
    · rw [max_eq_right hab]
      nlinarith
    · rw [max_eq_left hab]
      nlinarith
  have aux_sym_2439 : 0 < ⌈max A B⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_step_21920)
  have h_step_27044 : (0 : ℝ) < ⌈max A B⌉₊ := by exact_mod_cast aux_sym_2439
  have h1 : (⌈max A B⌉₊ : ℝ) ≤ 2 * max A B := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max A B by linarith)
    linarith
  have h2 := Real.log_le_log h_step_27044 h1
  rw [Real.log_mul (by norm_num) (by linarith)] at h2
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith

theorem log_le_lem_182 (hH : aux_sym_9833.expNnrealDef_4) : ∀ ce C : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ),
    ∀ hS : AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R,
    ∀ i₀ : ℕ, (i₀ : ℝ) * η ≤ C * Real.log Θ + 1 →
    ∀ e : ℕ, e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      aux_sym_9833.integralNnrealFinsetDef sc.n (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565)
          fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0)
        (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565)
          fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) ≤ sc.T ∧
      ∃ (q : ℕ) (_ : NeZero q), (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q ∧
        Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
        Nonempty (w.AuxNs3805 sc q (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565)
          fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0)) := by
  intro ce C
  obtain ⟨cF, hF⟩ := aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  obtain ⟨aux_sym_10316, hD⟩ := AuxNs259.log_le_lem_412 0 (max cF C)
  refine ⟨max aux_sym_10316 (1000 * (cF + 3) + 3000), fun c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS i₀ hi₀ e he
  have h_step_36264 : aux_sym_10316 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_30259 : 1000 * (cF + 3) + 3000 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have h_step_23845 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_step_16016
  have h_step_13241 : Θ ^ c ≤ sc.T := hS.fld_2450
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hS.fld_220 hS.aux_sym_4392.aux_sym_9024)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_step_21377 := AuxNs200.AuxStruct21.aux_lem_30996 hx h_step_36264 hS.aux_sym_4392
  have h_step_55827 : Θ ^ aux_sym_10316 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 h_step_36264) h_step_13241
  have h_step_15033 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
  have hi₀' : (i₀ : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    refine hi₀.trans ?_
    have : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have := mul_le_mul_of_nonneg_right this h_step_15033
    linarith
  obtain ⟨h_step_5876, h_step_36235, h_step_26254⟩ := hD ce B x sc h η Θ hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565 h_step_21377 (Nat.zero_le _) hS.aux_sym_4140 h_step_16016
    h_step_55827 hS.fld_144 hi₀' hS.log_fld_28
  obtain ⟨hst, h_step_44133, h1b, hsupp⟩ := MeasurableExpNs.ne_zero_of_log_lem_2 hS.hh hS.hη hS.aux_sym_600 hS.aux_sym_2600 i₀ aux_sym_2565 hS.log_fld_28
  have h_step_10953 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β := (one_le_pow₀ aux_sym_9572).trans h_step_36235.2.2.1
  have h_step_51269 : (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β ≤ h := by
    show h * Real.exp (-((i₀ : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (i₀ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hS.hη.le
      linarith))
  have h_step_23650 : (1 : ℝ) ≤ h := h_step_10953.trans h_step_51269
  have h_step_10118 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.aux_sym_9979 P hP
    exact h7.trans (sc.aux_sym_7862 P hP).2
  have h_step_33655 : (0 : ℝ) < sc.Y := lt_of_lt_of_le (by norm_num) h_step_10118
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le h_step_33655]
    exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h_step_10118
  have h_step_4250 : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_step_8188 (Nat.cast_nonneg sc.n)
    linarith [hS.log_fld_32]
  have h_step_32202 : Real.log h ≤ Θ := by
    have h_step_36435 : h ≤ h * sc.T := le_mul_of_one_le_right (by linarith) aux_sym_9572
    exact (Real.log_le_log hS.hh h_step_36435).trans hS.log_fld_11
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have h_step_36435 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
    exact (Real.log_le_log aux_sym_4786 h_step_36435).trans hS.log_fld_11
  have h_step_8739 : aux_sym_9833.integralNnrealFinsetDef sc.n (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) (aux_sym_142.nnrealFinsetIndicatorDef_6 (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) fun i => if i ∈ AuxNs1530.finsetDef_351 η i₀ aux_sym_2565 then m else 0) ≤ sc.T := by
    have h_step_35208 : (1 : ℝ) ≤ 3 * h := by linarith
    refine (aux_sym_9833.log_le_of_measurable_nnreal_lem_2 hst.1 h1b h_step_35208 fun j μ aux_sym_8036 =>
      ⟨lt_of_le_of_lt h_step_10953 (hsupp j μ aux_sym_8036).1, (hsupp j μ aux_sym_8036).2⟩).trans ?_
    have h_step_27671 : Real.log (3 * h) = Real.log 3 + Real.log h := Real.log_mul (by norm_num) hS.hh.ne'
    have h_step_17757 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have h_step_17229 : 0 ≤ Real.log (3 * h) := Real.log_nonneg h_step_35208
    calc (sc.n : ℝ) * Real.log (3 * h) ≤ Θ * (Θ + 2) := mul_le_mul h_step_4250 (by rw [h_step_27671]; linarith) h_step_17229 h_step_23845.le
      _ ≤ Θ ^ 3 := aux_le_lem_5234 h_step_16016
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 (by omega)
      _ ≤ sc.T := h_step_13241
  have h_step_2030 : 40 * ((cF : ℝ) + 20) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (aux_le_lem_10166 h_step_16016 cF).trans (aux_le_lem_4471 h_step_36657 aux_sym_4786 (by omega) h_step_13241)
  have h_step_44204 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨A, h_step_53407⟩ : ∃ A : ℝ, A = (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 := ⟨_, rfl⟩
  obtain ⟨aux_sym_4879, h_step_18648⟩ : ∃ aux_sym_4879 : ℝ, aux_sym_4879 = sc.Y ^ sc.n * (h * sc.T) ^ cF := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [h_step_53407]
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by norm_num)
      (by positivity)) h4 (by norm_num) (by positivity)
    simpa using this
  have h_step_22233 : (m : ℝ) ≤ Θ := hS.fld_2815
  have h_step_46586 : Real.log A ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) + 13 * Θ := h_step_53407 ▸ log_le_lem_248 aux_sym_4786 he h_step_22233 h_step_8625
  have h_step_47213 : Real.log aux_sym_4879 ≤ ((cF : ℝ) + 1) * Θ := by
    rw [h_step_18648, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hS.log_fld_32
    have h2 : (cF : ℝ) * Real.log (h * sc.T) ≤ cF * Θ := mul_le_mul_of_nonneg_left hS.log_fld_11 (Nat.cast_nonneg _)
    linarith
  have h_step_21920 : 1 ≤ max A aux_sym_4879 := hA1.trans (le_max_left _ _)
  have aux_sym_2439 : 0 < ⌈max A aux_sym_4879⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos h_step_21920)
  have h_step_46329 : NeZero ⌈max A aux_sym_4879⌉₊ := ⟨aux_sym_2439.ne'⟩
  have h_step_7959 : Real.log ⌈max A aux_sym_4879⌉₊ ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    log_le_lem_672 hA1 h_step_16016 h_step_46586 h_step_47213 h_step_2030
  refine ⟨h_step_8739, ⌈max A aux_sym_4879⌉₊, h_step_46329, ?_, h_step_7959, ?_⟩
  · rw [← h_step_53407]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  · have h_step_17974 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T := by nlinarith
    have h_step_51262 : ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T) ^ cF ≤ sc.G :=
      (pow_le_pow_right₀ h_step_17974 (le_max_left cF C)).trans h_step_26254
    have h_step_9267 : sc.Y ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565).β * sc.T) ^ cF ≤ ⌈max A aux_sym_4879⌉₊ := by
      refine le_trans ?_ ((le_max_right A aux_sym_4879).trans (Nat.le_ceil _))
      rw [h_step_18648]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le) cF) (by positivity)
    exact hF w sc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 i₀ aux_sym_2565) (aux_sym_9833.AuxNs3631.aux_lem_15531   h_step_36235 (le_max_left cF C))
      h_step_51262 hS.aux_sym_4392.aux_sym_3761 h_step_5876.1.2 _ _ hst h_step_44133 h1b h_step_9267
      (h_step_7959.trans (le_trans (by linarith [Real.rpow_nonneg aux_sym_4786.le (1 / 1000 : ℝ)])    h_step_44204))

end aux_sym_10207.Base.AuxNs2827
