module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
import Proofs.CoreArithmetic.CorollariesCoreArithmeticIff

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem matrix_linear_eq_of_matrix_det_lem_52 (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hJ' : MatrixLinearNs2686 J') (diff_det_eq_of_matrix_lem_6 : J'.det = J.det) (h_step_hyp_36114 : g * J = J * g)
    (h_step_hyp_1936 : g * J' = J' * g) (hg : ¬ IsZmodMatrixZmodExistsPred g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have h_det_le_hyp_6 : J.det ≠ 0 := by simpa using matrix_eq_zero_lem_168.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have matrix_linear_mem_lem_1702 : c * 2 = 0 := by simpa [Matrix.trace_smul] using matrix_eq_zero_lem_168.1
    have hc : c = 0 := (mul_eq_zero.mp matrix_linear_mem_lem_1702).resolve_right two
    apply h_det_le_hyp_6
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := zmod_eq_of_matrix_lem_8 hJs h_step_hyp_36114
  obtain ⟨u, v, huv⟩ := zmod_eq_of_matrix_lem_8 hgs h_step_hyp_1936.symm
  have h_step_hyp_41564 : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have matrix_linear_mem_lem_1702 : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [h_step_hyp_41564] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, matrix_eq_zero_lem_168.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp matrix_linear_mem_lem_1702).resolve_right two
  rw [hc, zero_smul, zero_add] at h_step_hyp_41564
  have hw : (v * y) * (v * y) = 1 := by
    have := diff_det_eq_of_matrix_lem_6
    rw [h_step_hyp_41564, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right h_det_le_hyp_6
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [h_step_hyp_41564, h, one_smul]
  · right
    rw [h_step_hyp_41564, h, neg_one_smul]

end Corollaries.ConvexMeasureNs62
