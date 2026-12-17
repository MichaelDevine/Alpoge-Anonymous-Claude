module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Topology.FilterExpLogIff
public import Proofs.General.ExpLogNnreal3
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.ZMod.ZmodLogNnreal
public import Proofs.Measure.MeasureZmodLogLe6
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist23

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs6398

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter aux_sym_10207.Base

theorem log_le_lem_207 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y S Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      AuxNs243 (AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ => ⟨5, 300, fun C c hC hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hSt W _ h_step_31419 h_step_16388 y R' D o U δ e₁ S Λ e h_step_17547 h_step_40703 hD0 h_step_24382 h_step_6475 aux_sym_6035 he₁ he0
    h_step_24673 h_step_34305 hST aux_sym_8118 aux_sym_3777 hy hMod h_step_46904 h_step_36575
  have hs := hSt.aux_sym_4392
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_14812 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_step_36657 hk).trans hSt.fld_2450
  have h_step_18917 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ aux_sym_9572 hk).trans hs.fld_2143
  have h_step_11765 : Θ ^ 10 ≤ sc.T := h_step_14812 10 (by omega)
  have h_step_6786 : sc.T ^ 7 ≤ h := h_step_18917 7 (by omega)
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_6786
  have h_step_7459 : 0 < h := by linarith
  have h_step_8675 : (10000 : ℝ) ≤ Θ ^ 2 := by
    have := mul_le_mul hΘ hΘ (by norm_num) h_step_23845; linarith
  have h_step_54183 : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hΘ h_step_23845; linarith
  have h_step_36546 : (10000000000 : ℝ) ≤ sc.T := by
    have a : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have b := h_step_14812 5 (by omega)
    norm_num at a
    linarith
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log h_step_41466 (le_mul_of_one_le_left h_step_41466.le h_step_23650)
    linarith [hSt.log_fld_11]
  have h_step_13024 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    have : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    rw [this, Real.log_mul (by positivity) (by positivity)]
    linarith [hSt.log_fld_11]
  have h_step_13744 : 2 * Θ ≤ sc.T := by
    have := h_step_14812 2 (by omega)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have aux_sym_6200 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne W)
  have h_step_13874 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_step_4773 : 0 ≤ Real.log W := Real.log_nonneg aux_sym_6200
  have h_step_23626 : (W : ℝ) ≤ N := by
    have a : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
    have b := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ W)
    linarith
  have h_step_6928 : Real.log W ≤ Θ := (Real.log_le_log (by linarith) h_step_23626).trans hSt.aux_sym_9794
  have h_step_33947 : sc.T ≤ W := by
    have h_step_17156 : (1 : ℝ) ≤ (16 / ε) ^ m :=
      one_le_pow₀ (by rw [le_div_iff₀ hSt.ε_pos]; linarith [hSt.aux_sym_4997])
    have a : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
    have b := mul_le_mul_of_nonneg_right h_step_17156 (pow_nonneg h_step_41466.le c)
    linarith
  have h_step_35918 : 1 ≤ Real.log W := by
    have he : Real.exp 1 ≤ W := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by simp [AuxStruct196]
  have h_step_9480 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by
      rw [hSt.fld_690]
      exact Nat.ceil_pos.mpr (by have := hSt.ε_pos; positivity)
    exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ m := by positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = Real.sqrt ((Fintype.card (AuxStruct196 κ m) : ℝ) * (Real.log N + Real.log W)) :=
    ⟨_, rfl⟩
  have h_step_2389 : σ ^ 2 = (Fintype.card (AuxStruct196 κ m) : ℝ) * (Real.log N + Real.log W) := by
    rw [hσ, Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))]
  have h_step_41279 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ1 : 1 ≤ σ := by
    have hk : (1 : ℝ) ≤ κ * (m + 1) := by
      have := mul_le_mul h_step_9480 (by linarith : (1 : ℝ) ≤ m + 1) zero_le_one (by linarith); linarith
    have hsum : (1 : ℝ) ≤ Real.log N + Real.log W := by linarith
    have : 1 ≤ σ ^ 2 := by
      rw [h_step_2389, hM]
      have := mul_le_mul hk hsum zero_le_one (by linarith)
      linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self h_step_41279 hlt
    linarith
  have h_step_40464 : σ ≤ Θ ^ 2 := by
    have a1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hSt.fld_1792 (by linarith [hSt.fld_2815]) (by positivity) h_step_23845
    have a2 : Real.log N + Real.log W ≤ 2 * Θ := by linarith [hSt.aux_sym_9794]
    have a3 : (κ : ℝ) * (m + 1) * (Real.log N + Real.log W) ≤ Θ * (Θ + 1) * (2 * Θ) :=
      mul_le_mul a1 a2 (by linarith) (by positivity)
    have aux_sym_6438 : 0 ≤ Θ ^ 2 * (Θ ^ 2 - 2 * Θ - 2) := mul_nonneg (by positivity) (by linarith)
    have : σ ^ 2 ≤ (Θ ^ 2) ^ 2 := by rw [h_step_2389, hM]; linarith
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self (by positivity) hlt
    linarith
  have h_step_52940 : σ ≤ sc.T := h_step_40464.trans (h_step_14812 2 (by omega))
  have h_step_45267 : Real.log ((∏ _α : AuxStruct196 κ m, (N : ℝ)) * ∏ _α : AuxStruct196 κ m, (W : ℝ)) ≤ σ ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (pow_ne_zero _ (ne_of_gt (by linarith))) (pow_ne_zero _ (ne_of_gt (by linarith))),
      Real.log_pow, Real.log_pow, h_step_2389]
    exact le_of_eq (by ring)
  have h_step_14704 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 aux_sym_9572)
  have hL : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have : Real.log (σ * sc.T) ≤ Real.log (sc.T ^ 2) :=
      Real.log_le_log (mul_pos (by linarith) h_step_41466) (by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_52940 h_step_41466.le)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hA : 220 * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ 661 * Θ ^ 3 := by
    have h1 : σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 2 * (1 + 2 * Θ) :=
      mul_le_mul h_step_40464 (by linarith) (by linarith) (by positivity)
    have t2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right hΘ (sq_nonneg Θ); linarith
    linarith
  have aux_sym_9739 : 3306 * Θ ^ 3 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_step_8675 (pow_nonneg h_step_23845 3)
    have := pow_nonneg h_step_23845 3
    linarith
  have h_step_7507 : 1 ≤ Θ ^ 3 := one_le_pow₀ h_step_36657
  have hsq : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
    rw [← Real.rpow_add h_step_41466]; norm_num
  have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_step_41466.le _
  have h_step_37202 : 10 ≤ sc.T ^ (1 / 2 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have hss : 10 * sc.T ^ (1 / 2 : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_right h_step_37202 hs0; linarith
  have h_step_11874 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : Θ ^ 5 * Θ ^ 5 ≤ sc.T := by linarith [h_step_11765]
    by_contra hlt
    push_neg at hlt
    have := mul_self_lt_mul_self hs0 hlt
    linarith
  have aux_sym_10464 : (100 : ℝ) ≤ sc.T ^ 2 := by
    have := mul_le_mul aux_sym_9572 h_step_49552 (by norm_num) h_step_41466.le; linarith
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right aux_sym_9572 h_step_41466.le; linarith
  have h_step_20182 : sc.T ^ 2 ≤ h * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_step_23650 (sq_nonneg sc.T); linarith
  have hr : AuxStruct74 (h * sc.T ^ 2) sc.T sc.T⁻¹ := by
    refine ⟨?_, by linarith, ?_, ?_, le_of_eq (one_div _), inv_le_one_of_one_le₀ aux_sym_9572, ⟨sc.ω, ?_⟩⟩
    · linarith
    · linarith
    · have aux_sym_10106 : sc.T ^ 6 ≤ h := h_step_18917 6 (by omega)
      have : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
    · have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
      have h_step_28323 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h_step_7459.le h_step_23650) (sq_nonneg sc.T); linarith
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (by positivity) h_step_28323 140
        _ = (h * sc.T) ^ 280 := by ring
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 (by omega)
        _ ≤ sc.ω.Λ := hs.fld_1990
  have h_step_35652 : 0 ≤ h * sc.T := by positivity
  have a1 : h * sc.T * 10000000000 ≤ h * sc.T * sc.T := mul_le_mul_of_nonneg_left h_step_36546 h_step_35652
  have a2 : sc.T ^ 8 ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_right h_step_6786 h_step_41466.le; linarith
  have a3 : 100 * sc.T ^ 7 ≤ sc.T ^ 8 := by
    have := mul_le_mul_of_nonneg_right h_step_49552 (pow_nonneg h_step_41466.le 7); linarith
  have hP : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_step_13024.trans h_step_13744) (pow_nonneg h_step_41466.le 6); linarith
  have h_step_34119 : sc.T ^ 8 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_19628 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hD1 : D + 10 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_step_22168 : 0 ≤ sc.T ^ 7 := pow_nonneg h_step_41466.le 7
  have h_step_23336 : (53 : ℝ) ≤ sc.T ^ (1 / 50 : ℝ) := by
    have b : (53 : ℝ) ^ 50 ≤ sc.T := by
      have a : (53 : ℝ) ^ 50 ≤ Θ ^ 50 := pow_le_pow_left₀ (by norm_num) (by linarith) 50
      linarith [h_step_14812 50 (by omega)]
    calc (53 : ℝ) = ((53 : ℝ) ^ (50 : ℕ)) ^ (1 / 50 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 50 : ℝ) := Real.rpow_le_rpow (by positivity) b (by norm_num)
  have h_step_17783 : 53 * sc.T⁻¹ ≤ sc.T ^ (-(49 / 50 : ℝ)) := by
    have hsplit : sc.T ^ (-(49 / 50 : ℝ)) = sc.T⁻¹ * sc.T ^ (1 / 50 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h_step_41466]; norm_num
    rw [hsplit]
    have : 0 < sc.T⁻¹ := inv_pos.mpr h_step_41466
    have := mul_le_mul_of_nonneg_left h_step_23336 this.le
    linarith
  have h_step_47183 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_9572
  have h_step_32936 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_step_36657 hC
  have h_step_31068 : R' ≤ sc.T := by linarith
  have hR1 : R' + 100 * (((1 / 5 : ℝ≥0) : ℝ) + 2) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 10 ≤ sc.T := by
    push_cast; linarith
  have h_step_31735 := log_of_zmod_nnreal_lem_7 (q := fun _ : AuxStruct196 κ m => N) (y := y) hr (1 / 5)
    (by exact_mod_cast (by linarith : (1 / 5 : ℝ) ≤ sc.T)) (fun _ : AuxStruct196 κ m => W) hσ1 h_step_52940 h_step_45267 h_step_31068 hR1 h_step_19628 hy
  have aux_sym_4595 := aux_lem_31831 hr 5 (by exact_mod_cast (by linarith : (5 : ℝ) ≤ sc.T)) hR1 hD1 h_step_31735
  refine aux_lem_32701 aux_sym_4595 ?_ ?_ ?_
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

end aux_sym_10207.Base.AuxNs6398
