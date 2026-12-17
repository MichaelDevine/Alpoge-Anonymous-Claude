module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_4924 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {c₁ c c' : ℕ} (h : algHomExpNnrealDef_2 L w c₁ c) (hc : c ≤ c') :
    algHomExpNnrealDef_2 L w c₁ c' := by
  intro β sc g hW a q aux_sym_2439 hst hon aux_sym_4153 hq h_step_38262
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_16388 : w.AuxNs5751 c sc g sc.T := aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxNs5751.aux_lem_21635 w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra aux_sym_8036
    rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
    have h1 := sc.ω.aux_sym_7409
    rw [aux_sym_8036, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.aux_sym_7862 P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g h_step_16388 a q hst hon aux_sym_4153 hq' h_step_38262
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.aux_sym_3123, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono h_step_13241,
    hy.ht.trans (mul_le_mul_of_nonneg_left h_step_13241 (by linarith))⟩, hd⟩

end aux_sym_10207.AuxNs6602
