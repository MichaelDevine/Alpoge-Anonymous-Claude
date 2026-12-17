module
public import Proofs.NumberField.NumberFieldMatrixDet47
import Proofs.Matrix.MatrixZmodPrimeIff

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem aux_sym_4250 (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (aux_sym_5952 : AuxNs6298 J) (hJ' : AuxNs6298 J') (aux_sym_6395 : J'.det = J.det) (h_step_31856 : g * J = J * g)
    (h_step_1682 : g * J' = J' * g) (hg : ¬ matrixZmodDef_25 g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have h_step_27745 : J.det ≠ 0 := by simpa using aux_sym_5952.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have aux_sym_6778 : c * 2 = 0 := by simpa [Matrix.trace_smul] using aux_sym_5952.1
    have hc : c = 0 := (mul_eq_zero.mp aux_sym_6778).resolve_right two
    apply h_step_27745
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := zmod_eq_of_matrix_lem_5 hJs h_step_31856
  obtain ⟨u, v, huv⟩ := zmod_eq_of_matrix_lem_5 hgs h_step_1682.symm
  have h_step_36675 : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have aux_sym_6778 : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [h_step_36675] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, aux_sym_5952.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp aux_sym_6778).resolve_right two
  rw [hc, zero_smul, zero_add] at h_step_36675
  have hw : (v * y) * (v * y) = 1 := by
    have := aux_sym_6395
    rw [h_step_36675, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right h_step_27745
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [h_step_36675, h, one_smul]
  · right
    rw [h_step_36675, h, neg_one_smul]

end AuxNs3019.AuxNs273
