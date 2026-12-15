import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs1182

variable (A : ConvexMeasureReductionNs)

theorem core_arithmetic_eq_lem_12282 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    matrixDef_274 A.F e * matrixDef_274 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [matrixDef_274, Ne.symm hk])
    (by simp)]
  simp [matrixDef_274, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_13160 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    (⊤ : A.M.Sub ι).map (matrixDef_274 A.F e) = ⊤ :=
  CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_8 (core_arithmetic_eq_lem_12282 A e)

theorem core_arithmetic_eq_lem_20014 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← core_arithmetic_eq_lem_13160 A e, A.dg.reindex e ⊤ (CoreArithmeticNs170.ConvexMeasureNs104.top ι)]

theorem core_arithmetic_eq_lem_3400 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_12710, A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.top ι) (CoreArithmeticNs170.ConvexMeasureNs104.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.matrix_log_prime_eq_zero_lem
  rw [unit, add_zero]

theorem abs_eq_zero_lem_406 (n : ℕ) : A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← core_arithmetic_eq_lem_3400, core_arithmetic_eq_lem_20014 A (Equiv.emptySum (Fin 0) Unit)]
    exact A.matrix_log_prime_eq_zero_lem
  | succ n ih =>
    rw [← core_arithmetic_eq_lem_20014 A ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm),
      core_arithmetic_eq_lem_3400, ih]

theorem matrix_log_prime_eq_zero_lem (ι : Type) [Fintype ι] : A.dg.deg (⊤ : A.M.Sub ι) = 0 := by
  classical
  rw [core_arithmetic_eq_lem_20014 A (Fintype.equivFin ι), abs_eq_zero_lem_406]

theorem log_prime_eq_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) {S : A.M.Sub ι}
    (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ t S).toReal :=
  (ENNReal.summable_toReal (A.dg.summable t S hS)).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

theorem core_arithmetic_le_of_matrix_lem_8 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {t : Matrix κ ι ℤ} {N : ℕ}
    (hN : 1 ≤ N) (ht : matrixMatrixDef_2 t ≤ N) (k : κ) (j : ι ⊕ κ) : (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t k j).natAbs ≤ N := by
  rcases j with i | j
  · exact (Finset.le_sup (f := fun p : κ × ι => (t p.1 p.2).natAbs) (Finset.mem_univ (k, i))).trans ht
  · by_cases h : k = j
    · simpa [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, Matrix.one_apply, h] using hN
    · simp [CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem, h]

end CoreArithmeticNs1182

open CoreArithmeticNs1182 in
theorem core_arithmetic_eq_lem_14048 (volume : MatrixLinearNs1594) (graph : CoreArithmeticNs3968) : CoreArithmeticNs1182 := by
  intro A ι κ _ _ _ _ t Λ N s hΛ hN ht
  have hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ) := CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (CoreArithmeticNs170.ConvexMeasureNs104.top ι) hΛ
  have convex_measure_eq_lem_7024 := volume A (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) _ N hS (by omega) (core_arithmetic_le_of_matrix_lem_8 hN ht)
  have cut := graph A t Λ hΛ
  have ker : ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t)) ⊥ =
      CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 (matrixMatrixDef_262 A.F t) Λ := by
    rw [CoreArithmeticFieldNs48.matrix_abs_lt_lem_44]
  have split : A.dg.deg ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ) = A.dg.deg Λ := by
    rw [A.dg.convex_measure_eq_lem_4092 _ _ (CoreArithmeticNs170.ConvexMeasureNs104.top ι) hΛ, matrix_log_prime_eq_zero_lem, zero_add]
  have rank : ConvexMeasureNs826.matrixLinearDef_900 (((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ).map (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t))) ≤ Fintype.card κ :=
    (ConvexMeasureNs826.core_arithmetic_le_lem_1328 le_top).trans_eq (by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass_2, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have tau : ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ)).toReal ≤
      A.B.tau_2 (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ) :=
    (log_prime_eq_of_matrix_lem A _ hS).sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have sizes : Fintype.card (ι ⊕ κ) + Fintype.card κ = Fintype.card ι + 2 * Fintype.card κ := by
    rw [Fintype.card_sum]; ring
  have mono : coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ) ≤ coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ) := mono_abs_le_lem_30 (by omega)
  rw [ker, split, sizes] at convex_measure_eq_lem_7024
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
