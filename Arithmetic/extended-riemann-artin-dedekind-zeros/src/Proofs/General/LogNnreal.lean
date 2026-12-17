module

public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist61

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

open Classical

variable {w : aux_sym_9833.AuxNs1686}

theorem of_log_nnreal_lem_10 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.AuxNs3805 sc Q p))
    (ζ : ZmodDistLogStruct2 w sc q p) (J : w.AuxNs3805 sc q p) :
    aux_sym_7087 ζ.toAuxStruct302 J.toAuxStruct96.toAuxStruct302 (2 / sc.T) ∧ aux_sym_7087 J.toAuxStruct96.toAuxStruct302 ζ.toAuxStruct302 (2 / sc.T) := by
  obtain ⟨Q, _, hQq, h_step_49029, ⟨h_step_42608⟩⟩ := hQ
  obtain ⟨h_step_29879, h_step_54251, -⟩ := aux_sym_7357.eq_of_log_nnreal_lem_2 hT hq J
  have h1 := aux_sym_7357.of_log_lem_32 hQq h_step_49029 h_step_42608 ζ h_step_29879
  rw [h_step_54251] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end aux_sym_10207.AuxNs259.AuxNs819
