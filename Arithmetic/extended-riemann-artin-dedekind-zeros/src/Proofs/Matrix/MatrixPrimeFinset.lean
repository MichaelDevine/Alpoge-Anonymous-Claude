module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Polynomial.PolyMatrixSubmodule10

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

def matrixDef_32 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem aux_eq_lem_11768 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    matrixDef_32 P u q e = toAuxStruct4 (matrixDef_148 P 0 q e) * matrixDef_277 !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (of_matrix_lem_360 (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [aux_sym_8762, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((matrixDef_148 P 0 q e i k : ℤ) : O) * matrixDef_277 !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [matrixDef_148]

theorem matrix_le_of_prime_lem {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (aux_sym_2199 : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      matrixDef_32 P u q e = toAuxStruct4 V * aux_sym_2199 ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ aux_sym_2199 i j -
        (toAuxStruct4 (trunc ℤ q e) * matrixDef_277 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨h_step_15740, V, L, h1, h2, h3, h4⟩ := aux_sym_9833.matrix_le_of_prime_lem_2 P hP 0 hq e
  refine ⟨toAuxStruct4 h_step_15740 * matrixDef_277 !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [aux_eq_lem_11768, h1]
    have hm : toAuxStruct4 (V * h_step_15740) = (toAuxStruct4 V : Matrix (Fin q) (Fin q) O) * toAuxStruct4 h_step_15740 :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, toAuxStruct4 h_step_15740 i k * matrixDef_277 !![(1 : O), u; 0, 1] e k j) -
      ∑ k, toAuxStruct4 (trunc ℤ q e) i k * matrixDef_277 !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : matrixDef_277 !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact matrix_eq_lem_212 e
    have h_step_54981 : (P : ℤ) ∣ h_step_15740 i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have aux_sym_10106 : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [aux_sym_10106] at h5
    obtain ⟨c, hc⟩ := h_step_54981
    refine ⟨(c : O), ?_⟩
    simp only [toAuxStruct4, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end aux_sym_9833.Field
