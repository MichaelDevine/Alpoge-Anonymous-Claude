module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem MatrixLinearNs2686.matrix_linear_eq_of_matrix_lem_8 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using matrix_eq_zero_lem_168.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem MatrixLinearNs2686.det_ne_zero_of_fin_place_matrix_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J.det ≠ 0 := by
  simpa using matrix_eq_zero_lem_168.2 0

theorem MatrixLinearNs2686.artin_galois_ne_of_separable_nat_deg_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact matrix_eq_zero_lem_168.2 a (by rw [h]; ring)

theorem MatrixLinearNs2686.matrix_linear_ne_zero_lem_244 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using matrix_eq_zero_lem_168.1
  apply matrix_eq_zero_lem_168.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem MatrixLinearNs2686.zmod_ne_zero_lem_124 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hp : p ≠ 2) : ¬ IsZmodMatrixZmodExistsPred J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := matrix_eq_zero_lem_168.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply MatrixLinearNs2686.det_ne_zero_of_fin_place_matrix_lem matrix_eq_zero_lem_168
  rw [hc, hc0]
  simp

end Corollaries.ConvexMeasureNs62
