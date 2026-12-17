module
public import Proofs.NumberField.NumberFieldMatrixTrace5
public import Proofs.Matrix.MatrixDetTraceNeZero7

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem matrix_det_ne_zero_lem_25 (hD : matrixTraceSubgroupDef) (hp : 7 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) (r₀ : GL (Fin 2) (ZMod p)) (hr₀ : r₀ ∈ G)
    (h_step_9362 : ∀ s : ZMod p, (r₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ s • 1) :
    ∃ (a : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (H : Subgroup (GL (Fin 2) (ZMod p))),
      J ≠ 0 ∧ J.trace = 0 ∧ (a = 1 ∨ a = 2) ∧ (a • 1 + J).det ≠ 0 ∧ H ≤ G ∧ H.relIndex G ≤ 60 ∧
      ∀ g ∈ H, ∃ c : ZMod p, ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
        c • (J * ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd two_pos hd
      omega
    exact_mod_cast h
  suffices key : ∃ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (H : Subgroup (GL (Fin 2) (ZMod p))),
      J ≠ 0 ∧ J.trace = 0 ∧ H ≤ G ∧ H.relIndex G ≤ 60 ∧
      ∀ g ∈ H, ∃ c : ZMod p, ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
        c • (J * ((g * r₀ * g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) by
    obtain ⟨J, H, h_step_35628, hJt, hHG, h_step_51623, aux_sym_4717⟩ := key
    obtain ⟨a, ha, aux_sym_6395⟩ := matrix_det_ne_zero_of_trace_lem_2 (by omega) J hJt
    exact ⟨a, J, H, h_step_35628, hJt, ha, aux_sym_6395, hHG, h_step_51623, aux_sym_4717⟩
  rcases hD p G with aux_sym_9614 | ⟨-, aux_sym_4296⟩ | ⟨ψ, h_step_43690, h_step_1804, hψ⟩
  · exact absurd aux_sym_9614 hG
  · set R : Matrix (Fin 2) (Fin 2) (ZMod p) := (r₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) with hR
    refine ⟨R - (R.trace / 2) • 1, Subgroup.center _ ⊓ G, ?_, ?_, inf_le_right, ?_, ?_⟩
    · intro h
      exact h_step_9362 _ (sub_eq_zero.mp h)
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast
      rw [div_mul_cancel₀ _ h2, sub_self]
    · rwa [Subgroup.inf_relIndex_right]
    · intro g hg
      have hc : g * r₀ * g⁻¹ = r₀ := by
        rw [← Subgroup.mem_center_iff.mp hg.1 r₀, mul_inv_cancel_right]
      refine ⟨1, ?_⟩
      rw [hc, one_smul, ← hR, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
  · refine ⟨ψ, G, h_step_43690, h_step_1804, le_rfl, by rw [Subgroup.relIndex_self]; norm_num, ?_⟩
    intro g hg
    exact hψ _ (G.mul_mem (G.mul_mem hg hr₀) (G.inv_mem hg))

end AuxNs3019
