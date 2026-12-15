module
public import Proofs.PolynomialRings.CoreArithmeticNs58CardEq274

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs58

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem polynomial_rings_le_lem_1148 (g : ℕ) : 2 ^ g ≤ polynomialRingsDef_590 g := by
  unfold polynomialRingsDef_590
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem polynomial_rings_le_lem_1610 (g : ℕ) : 2 ^ g ≤ polynomialRingsDef_658 g := by
  unfold polynomialRingsDef_658
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem polynomial_rings_eq_lem_5670 (hM : 0 < M) {C : ℕ} (h_mem_hyp_1406 : PolynomialRingsNs1810 g M C) (hC : 1 ≤ C)
    (a : CoreArithmeticNs3768 g M) :
    PolynomialRingsNs1654 (polynomialRingsDef_208 g M 1 (2 ^ g) 0 C 1) M 1 fun τ => matrixDef_668 M τ a := by
  refine polynomial_rings_prop_of_matrix_lem_20 hM h_mem_hyp_1406 hC le_rfl le_rfl one_pos _ (matrixSumMatrixDef_10 M a) (fun κ => matrixLinearDef_764 κ a)
    (matrix_linear_mem_lem_1004 M a) (fun x => by rw [combinatorics_graph_eq_lem_210, pow_one]) (fun Γ => ?_)
    fun κ => (combinatorics_graph_eq_lem_1360 hM (κ.1 a)).combinatorics_graph_prop_lem_1390 hM _
  rw [matrix_linear_eq_lem_6520 hM, Nat.cast_one, one_smul]

theorem polynomial_rings_eq_lem_404 (hM : 0 < M) {C : ℕ} (h_mem_hyp_1406 : PolynomialRingsNs1810 g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    PolynomialRingsNs1654 (polynomialRingsDef_208 g M (polynomialRingsDef_180 g) (polynomialRingsDef_590 g) (polynomialRingsDef_444 g) C (M ^ (2 * finrankDef_26 g))) M (abelianHeightsDef_282 g)
      fun τ => matrixDetMatrixDef_8 M τ f := by
  refine polynomial_rings_prop_of_matrix_lem_20 (k := abelianHeightsDef_282 g) hM h_mem_hyp_1406 hC (by unfold abelianHeightsDef_282; omega) (polynomial_rings_le_lem_1148 g)
    (pow_pos hM _) _ (combinatoricsGraphDef_520 M f) (fun κ => ((M : ℂ) ^ (2 * finrankDef_26 g)) • IsSumLtPred6 κ f)
    (matrix_linear_mem_lem_1772 M f) (combinatorics_graph_eq_lem_4014 M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, matrix_linear_eq_lem_8584 hM, Nat.cast_pow]
  · rw [IsSumLtPred6, smul_comm]
    exact (combinatorics_graph_prop_lem_450 hM (κ.1 ∘ f)).combinatorics_graph_prop_lem_1390 hM _

theorem polynomial_rings_eq_lem_2208 (hM : 0 < M) {C : ℕ} (h_mem_hyp_1406 : PolynomialRingsNs1810 g M C) (hC : 1 ≤ C)
    (E : Fin g → CoreArithmeticNs3768 g M) :
    PolynomialRingsNs1654 (polynomialRingsDef_208 g M (g + 2) (polynomialRingsDef_658 g) (polynomialRingsDef_820 g) C (M ^ g)) M (g + 2)
      fun τ => matrixDetMatrixDef_14 M τ E := by
  refine polynomial_rings_prop_of_matrix_lem_20 hM h_mem_hyp_1406 hC (by omega) (polynomial_rings_le_lem_1610 g) (pow_pos hM _) _ (matrixDetDef_70 M E)
    (fun κ => ((M : ℂ) ^ g) • sumDef_320 κ E) (matrix_linear_mem_lem_2110 M E) (combinatorics_graph_eq_lem_3500 M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, matrix_linear_eq_lem_11746 hM, Nat.cast_pow]
  · rw [sumDef_320, smul_comm]
    exact (combinatorics_graph_prop_lem_558 hM (κ.1 ∘ E)).combinatorics_graph_prop_lem_1390 hM _

end Arithmetic2.AbelianHeights.CoreArithmeticNs58
