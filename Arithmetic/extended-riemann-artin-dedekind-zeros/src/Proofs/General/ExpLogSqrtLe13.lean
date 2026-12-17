module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.Finset.LogNnrealFinsetLe11
public import Proofs.General.ExpLogSqrt4
public import Proofs.Metric.DistLogSqrt3
public import Proofs.Finset.LogSqrtNnreal
public import Proofs.Finset.LogSqrtNnrealLe
public import Proofs.Finset.LogNnrealFinsetLe12
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem exp_log_le_lem_95 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → expDef_21 η m g → (∀ α k, expDef_28 η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_45206 → 0 ≤ e → e ≤ 1 → h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ) →
    SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∃ S : AuxNs5245 w sc h η β r σ₀ q q₁ (fun α => aux_sym_5972 r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + aux_sym_7357.aux_decl_302 sc 9) (C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9) aux_sym_10453 (10 * h_step_45206 + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ZmodDistLogStruct2 w sc q ((aux_sym_5972 r (g α.1) α.2).aux_sym_3831 h η),
        (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) ∧
        aux_sym_7087 S.y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
          ((10 * e + aux_sym_7357.aux_decl_302 sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_47002, C₁, h₁⟩ := AuxNs3492.log_le_lem_371 hH
  obtain ⟨h_step_53793, C₂, h₂⟩ := AuxNs3492.log_sqrt_le_lem_74 hH
  obtain ⟨h_step_40920, h₃⟩ := AuxNs3492.log_sqrt_le_lem_14 hH
  obtain ⟨h_step_37877, C₄, h₄⟩ := AuxNs3492.log_le_lem_398 hH
  obtain ⟨h_step_4014, C₅, h₅⟩ := AuxNs3492.log_sqrt_le_lem_40 hH
  obtain ⟨h_step_12164, h₆⟩ := AuxNs3492.log_le_lem_717 hH
  refine ⟨h_step_47002 + h_step_53793 + h_step_40920 + h_step_37877 + h_step_4014 + h_step_12164, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_step_17870, h_step_22847⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_step_1136⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em hS hSt hβ hβ' hη aux_sym_600 hr h_step_32633 h_step_3053 hk
    hm aux_sym_4200 hq₁ h_step_34963 hlq hR₁ hR aux_sym_8036 hrn h_step_50624 h_step_19176 hD h_step_48948 ho hδ hU₁ hU₂ hδ₁ hem h_step_46987 he₀ he₁ hΛ Y
  have H : AuxNs3492.AuxNs327 ce (c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em :=
    ⟨hS, hSt, hβ, hβ', hη, aux_sym_600, hr, h_step_32633, h_step_3053, hk, hm, aux_sym_4200, hq₁, h_step_34963, hlq, hR₁, hR, aux_sym_8036, hrn, h_step_50624, h_step_19176, hD, h_step_48948,
      ho, hδ, hU₁, hU₂, hδ₁, hem, h_step_46987, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_30400 : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_step_22597 : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, h_step_42453⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  refine ⟨{
    fld_1735 := fun α j k => AuxNs3492.aux_le_lem_7284 r hr (g α.1) α.2 j k
    fld_497 := fun α j k => AuxNs3492.le_of_exp_lem_49 r hη k₀ (g α.1) (fun k hk => h_step_32633.2 α.1 k hk) α.2 j k
    fld_2099 := fun α j k hk => AuxNs3492.eq_zero_of_exp_lem_4 r (g α.1) (fun k hk => h_step_32633.2 α.1 k hk) α.2 j k hk
    fld_1798 := fun α j k hk => AuxNs3492.aux_eq_lem_15805 r hr (g α.1) α.2 j k (h_step_3053 α.1 k hk)
    y := AuxNs3492.auxDef_4646 q₁ Y.y
    rat := AuxNs207.aux_lem_32701 (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    aux_sym_9458 := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := aux_sym_10207.aux_sym_5838.of_nnreal_lem_6 (by
        have := mul_le_mul_of_nonneg_right h_step_30400 (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y)
    upper := fun ζ₁ hζ₁ => AuxNs207.aux_lem_29511
      (h_step_22847 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right h_step_22597 hδ₁
        have h₂' := mul_le_mul_of_nonneg_right h_step_22597 hem
        linarith)
    mod := h_step_1136 _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
    fld_1934 := hq₁ }, ζ, hζ, h_step_42453⟩

end aux_sym_10207.AuxNs259
