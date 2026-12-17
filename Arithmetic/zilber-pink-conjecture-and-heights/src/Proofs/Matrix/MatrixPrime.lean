import Proofs.Padic.PadicMatrixSubmoduleEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)
section gen
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K}
end gen
section h_step_38870
variable {l : ℕ} [Fact l.Prime]
end h_step_38870
section aux_sym_9828
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end aux_sym_9828
section h_step_22016
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_22016
section h_step_4004
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_4004
section h_step_24431
variable {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l}
  (d : aux_sym_5268 L l c a β B δ w t)
end h_step_24431
theorem aux_lem_22411 [aux_sym_4729.T.Sc] (hG : aux_sym_6671.aux_sym_6929.T.auxDef_9884) : aux_sym_6671.aux_sym_6929.T.auxDef_11408 := by
  intro c
  obtain ⟨aux_sym_7491, h_step_48981⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * aux_sym_7491 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : primeDef_91 L l β aux_sym_7491 c := h_step_48981 n L ℚ_[l] (aux_sym_10744 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := aux_le_lem_691 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * aux_sym_7491 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * aux_sym_7491 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * aux_sym_7491 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := aux_mem_lem_484 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact of_matrix_lem_191 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', aux_lem_25741 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact aux_lem_25741 (aux_lem_15302 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))
end aux_sym_6671.aux_sym_6929
