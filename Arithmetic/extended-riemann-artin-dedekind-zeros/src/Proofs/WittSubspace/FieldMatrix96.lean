module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.CombinatoricsGraph.AnalyticZeroFreePolyMatrix4

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

def matrixDef_96 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) : Matrix (Fin q) (Fin e) O :=
  fun i j => (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ)

theorem witt_subspace_eq_lem_2538 {O : Type} [CommRing O] (P : ℕ) (u : O) (q e : ℕ) :
    matrixDef_96 P u q e = toCoreArithmeticNs16 (polyMatrixDef_4 P 0 q e) * matrixDef_736 !![(1 : O), u; 0, 1] e := by
  ext i j
  have h := congrFun (congrFun (polynomial_rings_eq_of_matrix_lem_176 (A := O) !![(1 : O), u; 0, 1]
    ((P : O) * ((i : ℕ) : O), 1) e) ()) j
  simp only [matrixDef_770, Matrix.mul_apply, one_pow, mul_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    one_mul, zero_mul, zero_add] at h
  change (u + (P : O) * ((i : ℕ) : O)) ^ (j : ℕ) =
    ∑ k, ((polyMatrixDef_4 P 0 q e i k : ℤ) : O) * matrixDef_736 !![(1 : O), u; 0, 1] e k j
  rw [add_comm, ← h]
  simp [polyMatrixDef_4]

theorem padic_val_matrix_exists_of_prime_lem {O : Type} [CommRing O] (P : ℕ) (hP : P.Prime) (u : O) {q : ℕ} (hq : 1 ≤ q)
    (e : ℕ) :
    ∃ (IsDegAbsExistsPred : Matrix (Fin q) (Fin e) O) (V L : Matrix (Fin q) (Fin q) ℤ),
      matrixDef_96 P u q e = toCoreArithmeticNs16 V * IsDegAbsExistsPred ∧ L * V = ((P : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • 1 ∧
      (∀ i j, (P : O) ∣ IsDegAbsExistsPred i j -
        (toCoreArithmeticNs16 (trunc ℤ q e) * matrixDef_736 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) ∧
      padicValNat P (P ^ (q - 1) * (q - 1).factorial) ≤ 2 * q := by
  obtain ⟨h_step_hyp_17832, V, L, h1, h2, h3, h4⟩ := AnalyticZeroFree.padic_val_matrix_exists_of_prime_lem_2 P hP 0 hq e
  refine ⟨toCoreArithmeticNs16 h_step_hyp_17832 * matrixDef_736 !![(1 : O), u; 0, 1] e, V, L, ?_, h2, ?_, h4⟩
  · rw [witt_subspace_eq_lem_2538, h1]
    have hm : toCoreArithmeticNs16 (V * h_step_hyp_17832) = (toCoreArithmeticNs16 V : Matrix (Fin q) (Fin q) O) * toCoreArithmeticNs16 h_step_hyp_17832 :=
      Matrix.map_mul (f := Int.castRingHom O)
    rw [hm]
    exact Matrix.mul_assoc _ _ _
  · intro i j
    change (P : O) ∣ (∑ k, toCoreArithmeticNs16 h_step_hyp_17832 i k * matrixDef_736 !![(1 : O), u; 0, 1] e k j) -
      ∑ k, toCoreArithmeticNs16 (trunc ℤ q e) i k * matrixDef_736 !![(1 : O), u; 0, 1] e k j
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← sub_mul]
    apply Dvd.dvd.mul_right
    have hF : matrixDef_736 !![(1 : ℤ), 0; 0, 1] e = 1 := by
      rw [← Matrix.one_fin_two]
      exact matrix_det_coeff_ne_zero_lem e
    have h_eq_hyp_9622 : (P : ℤ) ∣ h_step_hyp_17832 i k - trunc ℤ q e i k := by
      have h5 := h3 i k
      rw [hF] at h5
      have core_arithmetic_eq_lem_23628 : (trunc ℤ q e * (1 : Matrix (Fin e) (Fin e) ℤ)) = trunc ℤ q e := Matrix.mul_one _
      rwa [core_arithmetic_eq_lem_23628] at h5
    obtain ⟨c, hc⟩ := h_eq_hyp_9622
    refine ⟨(c : O), ?_⟩
    simp only [toCoreArithmeticNs16, Matrix.map_apply, Int.coe_castRingHom]
    rw [← Int.cast_sub, hc]
    push_cast
    ring

end AnalyticZeroFree.Field
