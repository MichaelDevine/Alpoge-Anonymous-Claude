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

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem log_le_lem_345 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      AuxNs243 (aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y) (R' + Θ ^ C) (D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨4, 280, ?_⟩⟩
  intro C c hC hc B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS W q q₁ _ _ _ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ e₁ Λ e h_step_28969 hD0
    h_step_39816 ho h_step_55195 hδ he₁ he hΛ h_step_34305 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 aux_sym_10764
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hS.aux_sym_4140.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have aux_sym_2708 : (4 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_5649
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) aux_sym_2708
  have h_step_28278 : (10 : ℝ) ^ (50 : ℕ) ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hΘ : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_11874 : Θ ^ 5 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) hS.fld_2450
  have h_step_26633 : 100 * Θ ^ 4 ≤ sc.T := by
    have h' : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
      rw [show Θ ^ 5 = Θ * Θ ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_step_23845 4)
    linarith
  have h_step_52940 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by norm_num)) h_step_11874
  have hσ1 : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_step_36657
  have h_step_13241 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ aux_sym_9572 hk
  have hh : sc.T ^ c ≤ h := hS.aux_sym_4392.fld_2143
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) hh
  have aux_sym_2979 : sc.T ^ 6 ≤ h := le_trans (h_step_13241 6 (by omega)) hh
  have h_step_39491 : Real.log (h * sc.T) ≤ Θ := hS.log_fld_11
  have h_step_53906 : (h * sc.T) ^ c ≤ sc.ω.Λ := hS.aux_sym_4392.fld_1990
  set H := h * sc.T with h_step_41540
  have h_step_32104 : sc.T ≤ H := by rw [h_step_41540]; exact le_mul_of_one_le_left aux_sym_4786.le h_step_23650
  have h_step_6656 : (1 : ℝ) ≤ H := le_trans aux_sym_9572 h_step_32104
  have h_step_8519 : 0 < H := by linarith
  have h_step_51201 : (10 : ℝ) ^ 9 ≤ H := le_trans h_step_5649 h_step_32104
  have h_step_15063 : (10 : ℝ) ≤ H := le_trans (by norm_num) h_step_51201
  have hr : AuxStruct74 (H ^ 2) sc.T (1 / sc.T) :=
    { fld_1307 := le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_left₀ (by norm_num) h_step_15063 2)
      fld_2679 := h_step_5649
      fld_526 := le_trans h_step_32104 (le_self_pow₀ h_step_6656 (by norm_num))
      fld_780 := by
        calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
          _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right aux_sym_2979 (by positivity)
          _ ≤ h ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_23650 (by norm_num)) (by positivity)
          _ = H ^ 2 := by rw [h_step_41540]; ring
      fld_1423 := le_rfl
      fld_2776 := by rw [div_le_one aux_sym_4786]; exact aux_sym_9572
      aux_sym_7314 := ⟨sc.ω, by
        calc (H ^ 2) ^ 140 = H ^ 280 := by ring
          _ ≤ H ^ c := pow_le_pow_right₀ h_step_6656 (by omega)
          _ ≤ sc.ω.Λ := h_step_53906⟩ }
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have h_step_33088 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have aux_sym_8200 : Real.log (∏ _α : AuxStruct196 κ m, (N : ℝ)) ≤ (Θ ^ 2) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
    have h_step_22233 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.fld_2815]
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.aux_sym_9794 h_step_33088 (mul_nonneg h_step_23845 (by linarith))
          exact mul_le_mul h_step_14765 h_step_22233 (by positivity) h_step_23845
      _ ≤ (Θ ^ 2) ^ 2 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show (Θ ^ 2) ^ 2 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_step_23845 3)
  set s := sc.T ^ (1 / 2 : ℝ) with h_step_2211
  have hs0 : 0 ≤ s := Real.rpow_nonneg aux_sym_4786.le _
  have hss : s * s = sc.T := by rw [h_step_2211, ← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_4074 : 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have : s * s < 2 * 2 := mul_self_lt_mul_self hs0 hlt
    linarith
  have h_step_53037 : s ≤ sc.T / 2 := by
    have : 2 * s ≤ s * s := mul_le_mul_of_nonneg_right aux_sym_4074 hs0
    linarith
  have h_step_41321 : R' ≤ s := by linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log aux_sym_4786 h_step_32104) h_step_39491
  have h_step_15033 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hK : 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ Θ ^ 4 := by
    rw [NNReal.coe_one, one_div, div_inv_eq_mul, Real.log_mul (pow_pos (by linarith) 2).ne' aux_sym_4786.ne',
      Real.log_pow]
    have hA : 1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T) ≤ 4 * Θ := by push_cast; linarith
    have hQ : 100 * Θ ^ 3 ≤ Θ ^ 4 := by
      calc 100 * Θ ^ 3 = Θ ^ 3 * 100 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left hΘ (pow_nonneg h_step_23845 3)
        _ = Θ ^ 4 := by ring
    have h_step_49090 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_step_36657
    calc 20 * 1 * Θ ^ 2 * (1 + (((2 : ℕ) : ℝ) * Real.log Θ + Real.log sc.T)) + 2
        ≤ 20 * 1 * Θ ^ 2 * (4 * Θ) + 2 := by gcongr
      _ = 80 * Θ ^ 3 + 2 := by ring
      _ ≤ Θ ^ 4 := by linarith
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ sc.T := by rw [NNReal.coe_one]; exact aux_sym_9572
  have hRT : R' ≤ sc.T := by linarith
  have hR'' : R' + 20 * ((1 : ℝ≥0) : ℝ) * Θ ^ 2 * (1 + Real.log (Θ ^ 2 / (1 / sc.T))) + 2 ≤ sc.T := by
    linarith
  have hD' : D ≤ H ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc D * 10 ^ 9 ≤ D * H := mul_le_mul_of_nonneg_left h_step_51201 hD0
      _ ≤ H * H := mul_le_mul_of_nonneg_right h_step_39816 h_step_8519.le
      _ = H ^ 2 := by ring
  have key := log_of_zmod_nnreal_lem_5 hr 1 hρ (fun _ : AuxStruct196 κ m => q) hσ1 h_step_52940 aux_sym_8200 hRT hR'' hD' aux_sym_8683
  refine aux_lem_32701 key ?_ ?_ ?_
  ·
    have : Θ ^ 4 ≤ Θ ^ C := pow_le_pow_right₀ h_step_36657 (by omega)
    linarith
  ·
    rw [Real.log_pow]
    have h_step_15889 : 4 * Θ ≤ sc.T := by
      calc 4 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) h_step_23845
        _ = Θ ^ 2 := by ring
        _ ≤ sc.T := h_step_52940
    have h_step_6786 : sc.T ^ 7 ≤ sc.T ^ c := h_step_13241 7 (by omega)
    have aux_sym_10106 : 0 ≤ sc.T ^ 6 := by positivity
    have h' : 2 * sc.T ^ 6 * (((2 : ℕ) : ℝ) * Real.log H) ≤ sc.T ^ 7 := by
      push_cast
      calc 2 * sc.T ^ 6 * (2 * Real.log H) = sc.T ^ 6 * (4 * Real.log H) := by ring
        _ ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left (by linarith) aux_sym_10106
        _ = sc.T ^ 7 := by ring
    linarith
  ·
    have h_step_42554 : (10 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
      calc (10 : ℝ) = ((10 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_28278 (by norm_num)
    have h_step_18935 : (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
      calc (2 * ((1 : ℝ≥0) : ℝ) + 3) * (1 / sc.T) = 5 * sc.T ^ (-1 : ℝ) := by
            rw [NNReal.coe_one, Real.rpow_neg_one]
            ring
        _ ≤ sc.T ^ (1 / 50 : ℝ) * sc.T ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg aux_sym_4786.le _)
        _ = sc.T ^ (-(49 / 50 : ℝ)) := by
            rw [← Real.rpow_add aux_sym_4786]
            norm_num
    linarith

end aux_sym_10207.Base.AuxNs206
