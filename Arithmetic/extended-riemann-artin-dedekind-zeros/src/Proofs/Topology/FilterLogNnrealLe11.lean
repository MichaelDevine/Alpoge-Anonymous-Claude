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
public import Proofs.Topology.FilterExpLogLe19
public import Proofs.Topology.FilterExpLogLe7
public import Proofs.Topology.FilterSqrtNnrealLe
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem log_le_lem_784 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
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
      ∀ ζ₁ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc q₁ ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ₁ α)) →
        Le zmodDef_292 (aux_decl_105 1 (fun _ : AuxStruct196 κ m => q) y) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302) (e₁ + e + aux_decl_302 sc 9) := by
  obtain ⟨h_step_31684, hC⟩ := FilterExpNs7.aux_le_lem_10524 hH
  obtain ⟨h_step_17228, hF⟩ := FilterExpNs5.log_le_lem_785 hH
  refine ⟨max h_step_31684 h_step_17228, fun ce hce => ?_⟩
  obtain ⟨aux_sym_6769, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max aux_sym_6769 cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ hS W q q₁ _ _ _ h_step_31419 hqW h_step_10218 hq₁ y R' D o U δ e₁ Λ e h_step_28969 hD0 hD1 h_step_6475
    h_step_55195 hδ he₁ he h_step_24673 h_step_25591 aux_sym_8118 aux_sym_3777 aux_sym_8683 aux_sym_3024 h_step_40959 hcell ζ₁ hζ₁
  have h_step_43568 : aux_sym_6769 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_53901 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ aux_sym_9572
  have aux_sym_2708 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_44329 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) hqW
  have h_step_23626 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_31419
  have h_step_4122 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_53901) h_step_10218
  have h_step_5399 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_step_4122.trans h_step_44329)
  have h_step_7468 : W ≤ N := by exact_mod_cast h_step_23626
  obtain ⟨ζ, hζ⟩ := hC C c h_step_43568 B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W h_step_5399 h_step_7468
  obtain ⟨Q, h_step_42869, h_step_25255, h_step_49029, aux_sym_5952⟩ := hF C c hcF B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS W h_step_23626
  haveI : NeZero Q := h_step_42869
  have h_step_16016 : (100 : ℝ) ≤ Θ := hS.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have aux_sym_5406 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc3) hS.fld_2450
  have h_step_3251 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have h_step_22233 : (m : ℝ) ≤ Θ := hS.fld_2815
  have h_step_14765 : (κ : ℝ) ≤ Θ := hS.fld_1792
  have h_step_28070 : 0 < κ := by
    rw [hS.fld_690]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) = κ * (m + 1) := by
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have aux_sym_7333 : (0 : ℝ) < Fintype.card (AuxStruct196 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast h_step_28070
    positivity
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ h_step_3251
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_step_22516 := of_zmod_card_lem (q' := fun _ : AuxStruct196 κ m => q) (q₁' := fun _ : AuxStruct196 κ m => q₁) y
    (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (hcell ζ hζ) aux_sym_3024 hS.aux_sym_4140 hσ (fun _ => h_step_31419) (fun _ => h_step_10218)
    (fun _ => le_trans h_step_10218 h_step_44329)
  have h_step_3530 : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left aux_sym_2708 (Nat.cast_nonneg _)) (le_trans h_step_10218 h_step_44329)
  have h_step_42453 := card_of_log_nnreal_lem_11 (q := fun _ : AuxStruct196 κ m => W) (q' := fun _ : AuxStruct196 κ m => q₁)
    (Q := fun _ : AuxStruct196 κ m => Q) (a := fun α : AuxStruct196 κ m => (auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η)
    (fun _ => h_step_3530) (fun _ => h_step_25255) (fun _ => h_step_49029) hS.aux_sym_4140 hσ (fun α => (aux_sym_5952 α).some) hζ hζ₁
  have h3 := aux_lem_32163 h_step_22516 h_step_42453
  have h_step_1806 := FilterSqrtNs2.sqrt_le_lem_18 hS.aux_sym_4140 aux_sym_7333.le hσ h_step_24673 h_step_25591
  exact aux_lem_29511 h3 (by linarith)

end aux_sym_10207.Base.AuxNs206
