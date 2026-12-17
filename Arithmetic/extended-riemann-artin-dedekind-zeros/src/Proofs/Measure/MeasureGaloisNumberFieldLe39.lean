module

public import Proofs.Measure.MeasureGaloisNumberField221

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem aux_le_lem_5077 (E : AuxNs3964 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.aux_sym_7415
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have h_step_10953 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ h_step_45884) hlo

theorem aux_lem_3488 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, aux_sym_10207.aux_sym_7570 E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_step_11548 := aux_le_lem_5077 E
  have h_step_21650 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.fld_1571
    unfold AuxNs3964.Υ
    push_cast
    exact h
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_14938 : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_10218 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_step_26249 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold aux_sym_10207.aux_sym_7570 at hadm ⊢
  obtain ⟨-, h_step_9957⟩ := hadm
  obtain ⟨h_step_51285, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast h_step_26249
    have aux_sym_6640 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast h_step_14938
    have h_step_36360 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_42166
    have h_step_55298 : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one h_step_11548)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with h_step_2954 | h_step_2954
      · have h_step_41787 : E.Υ = 1 := by omega
        have h_step_53922 : F.q₁ = F.q :=  by rw [F.q₁_eq, h_step_41787, Nat.div_one]
        rw [h_step_41787] at h_step_51285 h_step_55298
        rw [h_step_53922]
        push_cast at h_step_51285 h_step_55298
        have h := mul_le_mul_of_nonneg_left h_step_55298 ha.le
        linarith
      · have h_step_44419 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast h_step_2954
        set a := E.sc.Y ^ F.m with h_step_6211
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left h_step_55298 ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have h_step_43705 : (0 : ℝ) < F.q₁ := by exact_mod_cast h_step_14938
    have aux_sym_5417 : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log h_step_43705 (by exact_mod_cast h_step_10218)
    exact le_trans (mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)) h_step_9957

end aux_sym_10207.AuxNs3964.AuxNs3204.AuxNs6324

end
