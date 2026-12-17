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

theorem log_le_lem_680 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      AuxNs462 (AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ H W _ h_step_31419 _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ h_step_24673 _ hS _ _ _
    hMod _ _
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.aux_sym_1209
  have h_step_16016 : (100 : ℝ) ≤ Θ := H.aux_sym_1209
  have aux_sym_5406 : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc) H.fld_2450
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) aux_sym_5406
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_5406
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_step_30850 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_step_13874 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_step_23626 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_step_30850.le (one_le_pow₀ aux_sym_9572)) h_step_31419
  have h_step_6928 : Real.log W ≤ Real.log N := Real.log_le_log h_step_30850 h_step_23626
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.fld_2815
    have hκ : (κ : ℝ) ≤ Θ := H.fld_1792
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_step_22641 : (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_33088 : Real.log N ≤ Θ := H.aux_sym_9794
    calc (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard h_step_33088 h_step_13874 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have h_step_17368 : (Fintype.card (AuxStruct196 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left h_step_6928 (Nat.cast_nonneg _)) h_step_22641
  have h_step_43319 := aux_lem_11021 hMod h_step_24673 hS
  have h_step_31735 := of_zmod_log_lem_6 (q' := fun _ : AuxStruct196 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) h_step_43319
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_22641)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_17368)
  have aux_sym_4595 := of_nnreal_lem_76 5 h_step_31735
  refine aux_lem_4921 aux_sym_4595 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end aux_sym_10207.Base.AuxNs6398
