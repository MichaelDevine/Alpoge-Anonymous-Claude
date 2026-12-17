import Proofs.Matrix.MatrixDetTraceLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
section h_step_44320
variable {K : Type} [Field K] (v : Val K)
end h_step_44320
section h_step_21526
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end h_step_21526
section h_step_31933
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) (v : Val K)
end h_step_31933
section h_step_4849
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K]
end h_step_4849
section auxDef_11606
variable {n n' : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (aux_sym_3583 n K)}
  (R : AuxNs2394 L T) (v : Val K)
end auxDef_11606
theorem aux_lem_25135 [aux_sym_4729.T.Sc] : aux_sym_6671.aux_sym_6929.T.aux_sym_7279 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_step_33489⟩, ⟨hps, aux_sym_8119, -⟩, ⟨hbe, h_step_41068, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := aux_sym_8119
  obtain ⟨hT, -, -⟩ := hsl'
  have h_step_23778 := hps
  obtain ⟨aux_sym_4595, -, -, -, -⟩ := h_step_23778
  have h_step_27032 := aux_sym_4595
  obtain ⟨he, -, h_step_50760, -, -⟩ := h_step_27032
  obtain ⟨hb, -⟩ := det_le_lem_12 v ok
  have aux_sym_989 : (0 : ℝ) ≤ b := by linarith
  refine ⟨of_matrix_lem_128 R v h_step_33489 (by omega) hps aux_sym_8119 h_step_41068 hgd,
    of_matrix_lem_128 R v ok (by omega) ⟨aux_sym_4595, aux_sym_4595, he, rfl, fun a => ?_⟩ aux_sym_8119 hbe ?_, ?_⟩
  · exact (h_step_50760 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show AuxNs34 v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← eq_of_submodule_lem_35 R he hT j y]
    exact aux_sym_8736.aux_sym_317 (hπ j) hy aux_sym_989 hs
  · intro a ha hz
    exact aux_lem_13215 v (aux_lem_10288 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end aux_sym_6671.aux_sym_6929
