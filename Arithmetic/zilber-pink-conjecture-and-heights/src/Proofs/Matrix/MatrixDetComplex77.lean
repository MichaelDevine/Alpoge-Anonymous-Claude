import Proofs.Matrix.MatrixDetRingHom46
import Proofs.MvPolynomial.MvpolyMatrixDet249
import Proofs.Polynomial.PolyRingHomComplex2
import Proofs.MvPolynomial.MvpolySubmoduleComplexLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs5718.AuxStruct4
open Matrix aux_sym_4729 aux_sym_4729.AuxNs924

theorem det_of_matrix_complex_lem_6 (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : aux_sym_6058 R) (c : n ≤ R) (h : ∀ i j, aux_sym_1701 R (P i j)) :
    aux_sym_1701 (A 9 R) P.det⁻¹ ∧ ∀ i j, aux_sym_1701 (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : aux_sym_1701 (aux_sym_9569^[12] R) P.det := aux_sym_4729.K.aux_sym_6424.det_lem_22 t c' h
  have hadj : ∀ i j, aux_sym_1701 (aux_sym_9569^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine aux_sym_4729.K.aux_sym_6424.det_lem_22 t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using aux_lem_17504 (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using aux_lem_17504 (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : aux_sym_9569^[16] R ≤ A 9 R := (aux_le_lem_5047 b).trans (aux_lem_29977 (by norm_num) R)
  have up' : aux_sym_9569^[12] R ≤ A 9 R := (aux_lem_25700 (by norm_num) R).trans up
  refine ⟨aux_sym_4729.AuxNs924.aux_sym_8505 (aux_sym_4729.K.AuxNs6209.aux_lem_4805 hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := aux_lem_24486 (aux_sym_4729.K.AuxNs6209.aux_lem_4805 hd) (hadj i j) (t.trans (aux_sym_2349 12 R))
  rw [← Function.iterate_add_apply] at m
  exact aux_sym_4729.AuxNs924.aux_sym_8505 m up

theorem aux_lem_24663 : detComplexDef_9 := fun R n P b c h => det_of_matrix_complex_lem_6 R n P b c h

end aux_sym_4729.AuxNs5718.AuxStruct4
