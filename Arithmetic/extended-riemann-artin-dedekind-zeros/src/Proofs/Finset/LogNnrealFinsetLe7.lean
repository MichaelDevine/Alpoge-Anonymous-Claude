module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.General.ExpLogNnrealDefs3
public import Proofs.Measure.MeasureZmodLog9

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.aux_sym_6797

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem log_le_lem_717 (hH : expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → aux_sym_2427)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em : ℝ),
    AuxNs327 ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ aux_sym_10453 h_step_45206 em →
    ∀ Y : SqrtNnrealCardStruct w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ aux_sym_10453 h_step_45206 em,
    AuxNs462 (aux_sym_7357.zmod_nnreal_aux (1 / 2) (fun _ : σ => q₂) Y.y) aux_sym_10453 (h_step_45206 + 20) em := by
  refine ⟨0, fun ce _ => ⟨2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ aux_sym_10453 h_step_45206 em H Y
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
  have h_step_21086 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_step_46413 : 0 ≤ Real.log q := Real.log_nonneg aux_sym_2439
  have h_step_43962 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_step_21086.le (one_le_pow₀ aux_sym_9572)) H.fld_50
  have h_step_34759 : Real.log q₂ ≤ Real.log q := Real.log_le_log h_step_21086 h_step_43962
  have hsum : (Fintype.card σ : ℝ) * Real.log q ≤ aux_sym_10453 := by
    rw [H.fld_402]
    calc (Fintype.card σ : ℝ) * Real.log q ≤ Θ * Θ :=
          mul_le_mul H.step.names H.log_fld_15 h_step_46413 (by linarith)
      _ = Θ ^ 2 := by ring
      _ ≤ _ := key
  have h_step_11829 : (Fintype.card σ : ℝ) * Real.log q₂ ≤ aux_sym_10453 :=
    le_trans (mul_le_mul_of_nonneg_left h_step_34759 (Nat.cast_nonneg _)) hsum
  refine aux_sym_7357.of_zmod_log_lem_11 (q' := fun _ : σ => q₂) (by norm_num) Y.mod ?_ ?_
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_step_11829

end aux_sym_10207.AuxNs259.aux_sym_6797
