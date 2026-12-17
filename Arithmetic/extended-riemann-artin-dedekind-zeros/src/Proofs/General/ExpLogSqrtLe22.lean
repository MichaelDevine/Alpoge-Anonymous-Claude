module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Finset.LogNnrealFinsetLe8
public import Proofs.General.LogSqrtNnrealLe8
public import Proofs.General.LogSqrtNnrealLe7
public import Proofs.ZMod.ZmodLogSqrt5
public import Proofs.ZMod.ZmodLogSqrtEq3
public import Proofs.Finset.LogNnrealFinsetLe7
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem exp_log_le_lem_6 (hH : expNnrealDef_4) : ∃ (h_step_15061 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).AuxNs149 m 0 (logDef_54 η)) → (∀ α, (b α).AuxNs149 r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → aux_sym_10453 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_45206 → 0 ≤ e → e ≤ 1 → h_step_45206 ≤ sc.T ^ (1 / 100 : ℝ) →
    SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em →
    Nonempty (ZmodSqrtNnrealStruct w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + aux_sym_7357.aux_decl_302 sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + aux_sym_7357.aux_decl_302 sc 9)
      (C * δ₁ + C * em + aux_sym_7357.aux_decl_302 sc 9) aux_sym_10453 (h_step_45206 + 20) em) := by
  obtain ⟨h_step_47002, C₁, h₁⟩ := aux_sym_6797.log_le_lem_371 hH
  obtain ⟨h_step_53793, C₂, h₂⟩ := aux_sym_6797.log_sqrt_le_lem_74 hH
  obtain ⟨h_step_40920, h₃⟩ := aux_sym_6797.log_sqrt_le_lem_14 hH
  obtain ⟨h_step_37877, h₄⟩ := aux_sym_6797.log_le_lem_398 hH
  obtain ⟨h_step_4014, C₅, h₅⟩ := aux_sym_6797.log_sqrt_le_lem_40 hH
  obtain ⟨h_step_12164, h₆⟩ := aux_sym_6797.log_le_lem_717 hH
  refine ⟨h_step_47002 + h_step_53793 + h_step_40920 + h_step_37877 + h_step_4014 + h_step_12164, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_step_17870, h_step_22847⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_step_1136⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em
    x1 aux_sym_9368 aux_sym_9616 aux_sym_647 aux_sym_3929 aux_sym_3541 aux_sym_3114 aux_sym_8301 aux_sym_651 aux_sym_6903 aux_sym_1278 aux_sym_6117 aux_sym_6508 aux_sym_3861 aux_sym_3822 aux_sym_6916 aux_sym_7251 aux_sym_5706 aux_sym_9650 aux_sym_2494 aux_sym_4752 aux_sym_7809 aux_sym_5396 aux_sym_4412 aux_sym_1153 aux_sym_3457 aux_sym_1140 aux_sym_10319 h_step_1401 h_step_11208 h_step_11582 h_step_48629 Y
  have H : aux_sym_6797.AuxNs327 ce (c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      aux_sym_10453 h_step_45206 em :=
    ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647, aux_sym_3929, aux_sym_3541, aux_sym_3114, aux_sym_8301, aux_sym_651, aux_sym_6903, aux_sym_1278, aux_sym_6117, aux_sym_6508, aux_sym_3861, aux_sym_3822, aux_sym_6916, aux_sym_7251, aux_sym_5706, aux_sym_9650, aux_sym_2494, aux_sym_4752, aux_sym_7809, aux_sym_5396, aux_sym_4412, aux_sym_1153, aux_sym_3457, aux_sym_1140, aux_sym_10319, h_step_1401, h_step_11208, h_step_11582, h_step_48629⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) aux_sym_9368.ge
  obtain ⟨h_step_49150, h_step_44586, h_step_6966, h_step_25168, h_step_42453⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  exact ⟨{
    y := aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y
    rat := AuxNs207.aux_lem_32701 (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    aux_sym_9458 := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    aux_sym_3679 := ⟨h_step_49150, h_step_44586, h_step_6966, h_step_25168, h_step_42453⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
    upper := fun ζ hζ => AuxNs207.aux_lem_29511 (h_step_22847 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) aux_sym_1140
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) aux_sym_10319
      linarith)
    mod := h_step_1136 _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y }⟩

end aux_sym_10207.AuxNs259
