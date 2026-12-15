import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724Part2
import Proofs.WittSubspace.FixedDegreeFinrank14Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Matrix

namespace WittSubspaceNs1186

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem det_eq_of_matrix_lem_118 (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (matrixMatrixDef_38 d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [matrixMatrixDef_38, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem witt_subspace_le_of_fin_place_matrix_lem_8 (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine WittSubspaceNs328.sum_le_of_fin_place_lem_10 w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem witt_subspace_eq_of_fin_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    infPlaceInfPlaceDef w B = 1 := by
  rw [infPlaceInfPlaceDef, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end WittSubspaceNs1186

open WittSubspaceNs1186 in
theorem matrix_det_abs_eq_lem : WittSubspaceNs1186 := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [witt_subspace_eq_of_fin_place_matrix_lem, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B diff_det_eq_of_matrix_lem_6 hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : infPlaceInfPlaceDef w B = infPlaceInfPlaceDef w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have h_det_eq_hyp_10 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h_le_hyp_6554 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have h_det_hyp_6 : d * B'.det = U.det * B.det * V.det := by
      rw [← det_eq_of_matrix_lem_118, ← heq, h_det_eq_hyp_10]
    have mvpoly_poly_tot_deg_le_lem_206 : d * B'.det ≠ 0 := by
      rw [h_det_hyp_6]; exact mul_ne_zero (mul_ne_zero h_le_hyp_6554 diff_det_eq_of_matrix_lem_6) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206
    have h_le_hyp_490 : B'.det ≠ 0 := right_ne_zero_of_mul mvpoly_poly_tot_deg_le_lem_206
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      witt_subspace_le_of_fin_place_matrix_lem_8 w (witt_subspace_le_of_fin_place_matrix_lem_8 w hU'.1 hint) hV'.1
    have h_deg_hyp_22 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have h_det_hyp_90 : w B.det = w d * w B'.det := by
      rw [← map_mul, h_det_hyp_6, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd h_deg_hyp_22, ih w B' h_le_hyp_490 hB', h_det_hyp_90, mul_inv]
