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
public import Proofs.Topology.FilterExpLogLe13
public import Proofs.Topology.FilterLogNnrealLe9
public import Proofs.Topology.FilterExpLog17
public import Proofs.Topology.FilterLogSqrtLe7

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

def zmodDef_224 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : AuxStruct302 w (∀ α, ZMod (q α))) : AuxStruct302 w (∀ α, ZMod (q α)) :=
  AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ => W) y)

theorem aux_decl_243 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C c : ℕ,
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
      AuxNs243 (zmodDef_224 W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      AuxNs462 (zmodDef_224 W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) (zmodDef_224 W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + aux_decl_302 sc 9) ∧
      ∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((auxDef_13334 m η (-(kl : ℤ)) α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 (zmodDef_224 W y) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (5 * e₁ + 5 * e + aux_decl_302 sc 9) := by
  obtain ⟨a1, aux_sym_5336⟩ := AuxNs6398.log_le_lem_207 hH
  obtain ⟨a2, aux_sym_5555⟩ := AuxNs6398.log_le_lem_680 hH
  obtain ⟨a3, aux_sym_3657⟩ := AuxNs6398.log_le_lem_859 hH
  obtain ⟨aux_sym_6438, aux_sym_9236⟩ := AuxNs6398.aux_lem_2224 hH
  refine ⟨max (max a1 a2) (max a3 aux_sym_6438), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := aux_sym_5336 ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨aux_sym_2246, c2, t2⟩ := aux_sym_5555 ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨aux_sym_6164, aux_sym_10146, aux_sym_9222⟩ := aux_sym_3657 ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨aux_sym_8862, aux_sym_10046, aux_sym_8421⟩ := aux_sym_9236 ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 aux_sym_2246) (max aux_sym_6164 aux_sym_8862), max (max c1 c2) (max aux_sym_10146 aux_sym_10046), ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ H W _ h_step_31419 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    h_step_50180 hMod h_step_46904 h_step_36575
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl aux_sym_2565 N R H W h_step_31419 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_50180 hMod h_step_46904 h_step_36575,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl aux_sym_2565 N R H W h_step_31419 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_50180 hMod h_step_46904 h_step_36575,
    aux_sym_9222 _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl aux_sym_2565 N R H W h_step_31419 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_50180 hMod h_step_46904 h_step_36575,
    aux_sym_8421 _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl aux_sym_2565 N R H W h_step_31419 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_step_50180 hMod h_step_46904 h_step_36575⟩

end aux_sym_10207.Base
