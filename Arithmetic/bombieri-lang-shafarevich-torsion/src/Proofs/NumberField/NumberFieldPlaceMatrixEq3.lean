import Proofs.NumberField.NumberFieldPlaceMatrix5
import Proofs.NumberField.NumberFieldPlaceMatrixLe2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Matrix

namespace AuxNs6784

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

omit [NumberField F] in
theorem det_eq_of_matrix_lem_18 (d : F) (B : Matrix (Fin n) (Fin n) F) :
    (matrixDef_28 d B).det = d * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [matrixDef_28, Fin.succAbove_zero, of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul]
  congr 1

theorem le_of_place_matrix_lem_9 (w : FinitePlace F) {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i k, w (A i k) ≤ 1) (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) :
    w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine AuxNs2021.sum_le_lem_184 w _ _ fun j _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one

theorem eq_of_place_matrix_lem (w : FinitePlace F) (B : Matrix (Fin 0) (Fin 0) F) :
    placeDef_12 w B = 1 := by
  rw [placeDef_12, AddSubgroup.index_eq_one, AddSubgroup.addSubgroupOf_eq_top]
  intro a _ k
  exact k.elim0

end AuxNs6784

open AuxNs6784 in
theorem aux_lem_9436 : AuxNs6784 := by
  intro hP hU hB hE F _ _ n
  induction n with
  | zero =>
    intro w B _ _
    simp [eq_of_place_matrix_lem, Matrix.det_isEmpty]
  | succ n ih =>
    intro w B aux_sym_6395 hint
    obtain ⟨U, V, d, B', hU', hV', heq, hB'⟩ := hE F n w B hint
    have hidx : placeDef_12 w B = placeDef_12 w (U * B * V) := by
      rw [(hU F _ w V (U * B) hV').2, (hU F _ w U B hU').1]
    have h_step_29205 : (U * B * V).det = U.det * B.det * V.det := by
      rw [Matrix.det_mul, Matrix.det_mul]
    have h_step_23455 : U.det ≠ 0 := fun h => by simpa [h] using hU'.2
    have hV0 : V.det ≠ 0 := fun h => by simpa [h] using hV'.2
    have h_step_4763 : d * B'.det = U.det * B.det * V.det := by
      rw [← det_eq_of_matrix_lem_18, ← heq, h_step_29205]
    have aux_sym_8200 : d * B'.det ≠ 0 := by
      rw [h_step_4763]; exact mul_ne_zero (mul_ne_zero h_step_23455 aux_sym_6395) hV0
    have hd : d ≠ 0 := left_ne_zero_of_mul aux_sym_8200
    have h_step_1735 : B'.det ≠ 0 := right_ne_zero_of_mul aux_sym_8200
    have hint' : ∀ i k, w ((U * B * V) i k) ≤ 1 :=
      le_of_place_matrix_lem_9 w (le_of_place_matrix_lem_9 w hU'.1 hint) hV'.1
    have h_step_54001 : w d ≤ 1 := by
      have := hint' 0 0
      rwa [heq] at this
    have h_step_51021 : w B.det = w d * w B'.det := by
      rw [← map_mul, h_step_4763, map_mul, map_mul, hU'.2, hV'.2, one_mul, mul_one]
    rw [hidx, heq, hB, Nat.cast_mul, hP F w d hd h_step_54001, ih w B' h_step_1735 hB', h_step_51021, mul_inv]
