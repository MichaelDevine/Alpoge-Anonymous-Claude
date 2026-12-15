module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs118

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

variable {A : MatrixLinearNs110} {k : ℕ}

theorem poly_coeff_eq_of_nat_deg_sum_lem_6 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.matrixDef_772 c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.matrixDef_772, Matrix.of_apply]
  ring

theorem poly_card_nat_deg_le_lem_4 (F : WittSubspaceNs1028 A k) (w : Fin k) : (F.polyProdDef_6 w).natDegree ≤ k - 1 := by
  unfold WittSubspaceNs1028.polyProdDef_6
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem poly_nat_deg_lt_lem_8 (F : WittSubspaceNs1028 A k) (j : Fin (2 * F.MatrixLinearNs1918)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.polyProdDef_6 w ^ (2 * F.MatrixLinearNs1918)).natDegree <
      k * (2 * F.MatrixLinearNs1918) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.polyProdDef_6 w ^ (2 * F.MatrixLinearNs1918))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.polyProdDef_6 w ^ (2 * F.MatrixLinearNs1918)).natDegree ≤ 2 * F.MatrixLinearNs1918 * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (poly_card_nat_deg_le_lem_4 F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.MatrixLinearNs1918 * (k - 1) + 2 * F.MatrixLinearNs1918 = k * (2 * F.MatrixLinearNs1918) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem matrix_eq_zero_lem_120 (F : WittSubspaceNs1028 A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.MatrixLinearNs1918)) (Fin (2 * F.MatrixLinearNs1918)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.matrix_linear_eq_lem_10600 v ^ (2 * F.MatrixLinearNs1918)) ∧
      ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470.matrixDef_772 (F.node v) (2 * F.MatrixLinearNs1918) (k * (2 * F.MatrixLinearNs1918)) * F.MatrixLinearNs16 =
        T * IsCoreArithmeticExistsPred526 ℤ (fun j : Fin (2 * F.MatrixLinearNs1918) => (j, v)) := by
  set Q : ℤ[X] := (F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have h_ne_zero_hyp_604 : Q.coeff 0 = F.matrix_linear_eq_lem_10600 v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, WittSubspaceNs1028.matrix_linear_eq_lem_10600]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.MatrixLinearNs1918)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, h_ne_zero_hyp_604]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [WittSubspaceNs1028.MatrixLinearNs16, Matrix.of_apply]
    rw [poly_coeff_eq_of_nat_deg_sum_lem_6 _ _ _ _ (poly_nat_deg_lt_lem_8 F j w)]
    simp only [IsCoreArithmeticExistsPred526, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.polyProdDef_6 w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, WittSubspaceNs1028.polyProdDef_6,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.MatrixLinearNs1918) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.polyProdDef_6 w ^ (2 * F.MatrixLinearNs1918)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end ArtinDedekindLSeries.CoreArithmeticNs1810.CombinatoricsGraphNs118
