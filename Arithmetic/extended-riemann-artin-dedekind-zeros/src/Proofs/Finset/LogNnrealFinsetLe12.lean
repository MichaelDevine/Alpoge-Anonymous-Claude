module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs4
public import Proofs.General.ExpLogNnrealLe6
public import Proofs.ZMod.ZmodLogNnreal

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3492

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_le_lem_717 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => nnrealDef_143 (nnrealDef_104 r (g α.1) α.2) (1 / 2))
      (fun α => logNnrealDef_4 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    AuxNs462 (auxDef_4646 q₁ Y.y) aux_sym_10453 (10 * h_step_45206 + 300) (10 * em) := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.step.ge
  have aux_sym_5406 : Θ ^ 2000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 hc) H.step.pow_le
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) aux_sym_5406
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_step_36657) aux_sym_5406
  have key : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 aux_sym_4786 (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact aux_sym_5406
  have aux_sym_2439 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_step_43705 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_step_46413 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_2439
  have h_step_10218 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_step_43705.le (one_le_pow₀ aux_sym_9572)) H.fld_1934
  have h_step_48964 : Real.log q₁ ≤ Real.log q := Real.log_le_log h_step_43705 h_step_10218
  have hsum : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ aux_sym_10453 := by
    rw [H.fld_402]
    calc (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.log_fld_15 h_step_46413 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have h_step_12448 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ aux_sym_10453 :=
    le_trans (mul_le_mul_of_nonneg_left h_step_48964 (Nat.cast_nonneg _)) hsum
  have h_step_31735 := of_zmod_log_lem_6 (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (θ := 1 / 10)
    (by rw [div_le_one (by norm_num)]; norm_num) Y.mod
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_12448)
  have aux_sym_4595 := of_nnreal_lem_76 10 h_step_31735
  refine aux_lem_4921 aux_sym_4595 ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end aux_sym_10207.AuxNs259.AuxNs3492
