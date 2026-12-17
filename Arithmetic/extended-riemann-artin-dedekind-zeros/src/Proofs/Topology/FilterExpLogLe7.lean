module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogNnreal3
public import Proofs.General.ExpLogSqrt5
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodDistEq4
public import Proofs.Topology.FilterExpLog15
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206.FilterExpNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem log_le_lem_785 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ),
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ W : ℕ, (W : ℝ) ≤ N →
    ∃ (Q : ℕ) (_ : NeZero Q), (W : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      ∀ α : AuxStruct196 κ m, Nonempty (w.AuxNs3805 sc Q ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := aux_sym_10207.aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨max cF (3000 * (cF + 2)), fun C c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W h_step_31419
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have h_step_54076 : 3000 * (cF + 2) ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.aux_sym_1209
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_10817 : aux_sym_4585 cF sc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565) sc.T :=
    aux_sym_9833.AuxNs3631.aux_lem_15531 hS.wide hcF
  have h_step_10953 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β := (one_le_pow₀ aux_sym_9572).trans hS.wide.2.2.1
  have h_step_17974 : (1 : ℝ) ≤ (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T := by nlinarith
  have h_step_17464 : ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF ≤ sc.G :=
    (pow_le_pow_right₀ h_step_17974 hcF).trans hS.aux_sym_8111
  have h_step_51269 : (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β ≤ h := by
    show h * Real.exp (-(kl * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hS.hη.le)))
  have h_step_45884 : (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T ≤ Real.exp Θ := by
    calc (expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le
      _ = Real.exp (Real.log (h * sc.T)) := (Real.exp_log (mul_pos hS.hh aux_sym_4786)).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.log_fld_11
  have hY : |sc.Y| ^ sc.n ≤ Real.exp Θ := by
    rcases le_or_gt |sc.Y| 1 with hy | hy
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (Real.one_le_exp h_step_23845)
    · have hy0 : 0 < |sc.Y| := by linarith
      calc |sc.Y| ^ sc.n = Real.exp (Real.log (|sc.Y| ^ sc.n)) := (Real.exp_log (pow_pos hy0 _)).symm
        _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow, Real.log_abs]
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.log_fld_32
  have hN : (N : ℝ) ≤ Real.exp Θ := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast h0)).symm
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.aux_sym_9794
  have h_step_18726 : 0 ≤ |sc.Y| ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF := by positivity
  have hzb : |sc.Y| ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF ≤
      Real.exp ((cF + 1) * Θ) := by
    calc |sc.Y| ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF
        ≤ Real.exp Θ * Real.exp Θ ^ cF :=
          mul_le_mul hY (pow_le_pow_left₀ (by linarith) h_step_45884 cF) (by positivity) (by positivity)
      _ = Real.exp ((cF + 1) * Θ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have h_step_37854 : (0 : ℝ) < ((W : ℝ) + 1) * sc.T ^ 10 := by positivity
  have hA1 : (1 : ℝ) ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.one_le_cast.2 (Nat.ceil_pos.2 h_step_37854)
  have h_step_3252 : ((W : ℝ) + 1) * sc.T ^ 10 ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_step_590 : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 :=
    (Nat.ceil_lt_add_one h_step_37854.le).le
  set z := |sc.Y| ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF with hz
  have hBc := Nat.ceil_lt_add_one h_step_18726
  have h_step_55322 := Nat.le_ceil z
  set Q : ℕ := ⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ * (⌈z⌉₊ + 1) with hQ
  have aux_sym_9943 : (Q : ℝ) = (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) * ((⌈z⌉₊ : ℕ) + 1) := by rw [hQ]; push_cast; ring
  have hB1 : (1 : ℝ) ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌈z⌉₊ : (0 : ℝ) ≤ _)]
  have h_step_17208 : Q ≠ 0 := by
    intro h0
    have : (Q : ℝ) = 0 := by exact_mod_cast h0
    rw [aux_sym_9943] at this
    nlinarith
  haveI : NeZero Q := ⟨h_step_17208⟩
  have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero h_step_17208
  have h_step_31429 : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ Q := by
    rw [aux_sym_9943]; exact le_mul_of_one_le_right (by linarith) hB1
  have hQz : z ≤ Q := by
    rw [aux_sym_9943]
    calc z ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hA1
  have h_step_12739 : (Q : ℝ) ≤ 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by
    have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have hW : (W : ℝ) + 1 ≤ N + 1 := by linarith
    have hA : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 3 * Real.exp Θ * sc.T ^ 10 := by
      have he1 := Real.one_le_exp h_step_23845
      calc ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 := h_step_590
        _ ≤ ((N : ℝ) + 2) * sc.T ^ 10 := by nlinarith
        _ ≤ 3 * Real.exp Θ * sc.T ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : ((⌈z⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.exp ((cF + 1) * Θ) := by
      have he1 := Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ cF + 1) h_step_23845)
      linarith
    have e : Real.exp Θ * Real.exp ((cF + 1) * Θ) = Real.exp ((cF + 2 : ℕ) * Θ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (Q : ℝ) ≤ (3 * Real.exp Θ * sc.T ^ 10) * (3 * Real.exp ((cF + 1) * Θ)) := by
          rw [aux_sym_9943]; exact mul_le_mul hA hB (by linarith) (by positivity)
      _ = 9 * sc.T ^ 10 * (Real.exp Θ * Real.exp ((cF + 1) * Θ)) := by ring
      _ = 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by rw [e]
  have h_step_6634 : Real.log Q ≤ 8 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
    have h_step_256 : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc Real.log Q ≤ Real.log (9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ)) := Real.log_le_log h_step_18664 h_step_12739
      _ = Real.log 9 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
      _ ≤ _ := by linarith
  set u := sc.T ^ (1 / 3000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_6458 : Θ ^ (cF + 2) ≤ u := by
    have h0 : (0 : ℝ) ≤ Θ ^ (cF + 2) := by positivity
    rw [hu, show (1 / 3000 : ℝ) = (3000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans hS.fld_2450
  have hk : ((cF + 2 : ℕ) : ℝ) ≤ Θ ^ (cF + 2) := by
    have h2 : ((cF + 2 : ℕ) : ℝ) ≤ 2 ^ (cF + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith [hS.aux_sym_1209]) _)
  have h_step_32386 : Θ ≤ u := (le_self_pow₀ h_step_36657 (by omega)).trans h_step_6458
  have h_step_34892 : (10 : ℝ) ^ 4 ≤ u := by
    have h1 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ h_step_36657 (by omega)
    have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hS.aux_sym_1209 2
    linarith [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num]
  have h_step_8625 : Real.log sc.T ≤ 3000 * u := by
    have := Real.log_le_rpow_div aux_sym_4786.le (by norm_num : (0 : ℝ) < 1 / 3000)
    rw [hu]; linarith [show sc.T ^ (1 / 3000 : ℝ) / (1 / 3000) = 3000 * sc.T ^ (1 / 3000 : ℝ) by ring]
  have hu3 : u ^ 3 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h_step_21676 : ((cF + 2 : ℕ) : ℝ) * Θ ≤ u * u := mul_le_mul (hk.trans h_step_6458) h_step_32386 h_step_23845 hu0
  have e1 : 10 ^ 4 * u ≤ u * u := mul_le_mul_of_nonneg_right h_step_34892 hu0
  have e2 : 10 ^ 4 * (u * u) ≤ u ^ 3 := by
    rw [show u ^ 3 = u * (u * u) by ring]; exact mul_le_mul_of_nonneg_right h_step_34892 (by positivity)
  have aux_sym_5417 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [← hu3]; linarith
  have h_step_40519 : Real.log Q ≤ sc.T := by
    refine aux_sym_5417.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨Q, inferInstance, ?_, aux_sym_5417, fun α => ?_⟩
  · calc (W : ℝ) * sc.T ^ 10 ≤ ((W : ℝ) + 1) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := h_step_3252.trans h_step_31429
  · obtain ⟨hon, hst, h_step_22516, -⟩ := FilterExpNs3.log_le_lem_593 hS.hh hS.hη hS.aux_sym_600 hS.ε_pos hS.aux_sym_4997 hS.m_pos hS.log_fld_28
      hS.aux_sym_9750 α.2
    have h_step_40341 : sc.Y ^ sc.n * ((expDef_50 h η hS.hh hS.hη hS.aux_sym_600 kl aux_sym_2565).β * sc.T) ^ cF ≤ Q := by
      refine le_trans ?_ hQz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans (abs_pow sc.Y sc.n).le
    exact hF w sc _ h_step_10817 h_step_17464 hS.aux_sym_4392.aux_sym_3761 hS.fld_1356 _ Q
      ⟨hst.1, hst.2.1, hst.2.2.1, fun k hk => hst.2.2.2 k (le_trans hS.aux_sym_2600 hk)⟩ hon h_step_22516 h_step_40341 h_step_40519

end aux_sym_10207.Base.AuxNs206.FilterExpNs5
