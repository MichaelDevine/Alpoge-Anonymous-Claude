import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026 Polynomial

namespace CoreArithmeticNs2224

variable {K : Type} [Field K]

def wittSubspaceDef_200 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem matrix_eq_lem_3002 (e : ℕ) : matrixDef_274 K (wittSubspaceDef_200 e).symm * matrixDef_274 K (wittSubspaceDef_200 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_2650 (e : ℕ) : matrixDef_274 K (wittSubspaceDef_200 e) * matrixDef_274 K (wittSubspaceDef_200 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_274, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_lem_11344 (e : ℕ) :
    matrixMatrixDef_262 K (matrixDef_212 Unit (Fin e)) * matrixDef_274 K (wittSubspaceDef_200 e) = matrixDef_770 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, matrixDef_212, matrixDef_274, wittSubspaceDef_200, matrixDef_770, matrixMatrixDef_262]

theorem core_arithmetic_eq_lem_1238 (e : ℕ) :
    matrixDef_274 K (wittSubspaceDef_200 e).symm * matrixMatrixDef_262 K (matrixDef_774 Unit (Fin e)) = matrixDef_328 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_774, matrixDef_274, wittSubspaceDef_200, matrixDef_328, matrixMatrixDef_262, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem coeff_eq_lem_358 (a : K) (n : ℕ) (i j : Fin n) :
    matrixDef_736 (matrixDef_488 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrixDef_736, matrixMatrixDef_274, matrixDef_488]

theorem core_arithmetic_eq_lem_4642 (a : K) (n : ℕ) :
    matrixDef_736 (matrixDef_488 a) n * matrixDef_736 (matrixDef_488 (-a)) n = 1 := by
  rw [← polynomial_rings_eq_of_matrix_lem_104, ← matrix_det_coeff_ne_zero_lem n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_488]

theorem core_arithmetic_eq_lem_21394 (a : K) (n : ℕ) :
    matrixDef_736 (matrixDef_488 (-a)) n * matrixDef_736 (matrixDef_488 a) n = 1 := by
  simpa using core_arithmetic_eq_lem_4642 (-a) n

theorem core_arithmetic_eq_of_matrix_lem_860 (a : K) (e : ℕ) :
    matrixDef_736 (matrixDef_488 a) (e + 1) * matrixDef_328 (1 : K) 0 e = matrixDef_328 1 a e * matrixDef_736 (matrixDef_488 a) e := by
  ext i j
  have IsPolyCoeffNatDegLePred6 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrixDef_736 (matrixDef_488 a) (e + 1) * matrixDef_328 (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [coeff_eq_lem_358, matrixDef_328]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [matrixDef_328, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) IsPolyCoeffNatDegLePred6, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_eq_lem_358, matrix_coeff_eq_lem_4, matrixCoeffDef_6, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end CoreArithmeticNs2224

open CoreArithmeticNs2224

theorem core_arithmetic_eq_lem_15352 : CoreArithmeticNs2224 := by
  intro A k E s hs e
  have hσ : ∀ n, matrixLinearDef_18 (matrixDef_736 (matrixDef_488 s) n) = matrixDef_736 (matrixDef_488 (s : A.F)) n := by
    intro n
    rw [matrixLinearDef_18, polynomial_rings_eq_of_matrix_lem_174]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDef_488]
  have h_step_hyp_40842 : ∀ n, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 n) := fun n => (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) n n).2
  have h_step_hyp_51926 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (coreArithmeticDef_2670 E s (e + 1)) := CoreArithmeticNs170.ConvexMeasureNs104.map _ (h_step_hyp_40842 _)
  have h_step_hyp_44418 : A.B.toConvexMeasureNs210.ConvexMeasureNs104 ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))) :=
    CoreArithmeticNs170.ConvexMeasureNs104.map _ h_step_hyp_51926
  have h_eq_hyp_4572 := A.dg.cut _ h_step_hyp_44418
  have core_arithmetic_eq_of_has_deriv_lem_2 := A.dg.reindex (wittSubspaceDef_200 e) _ h_step_hyp_51926
  have h_eq_hyp_2368 : 0 ≤ A.B.tau_2 (matrixDef_212 Unit (Fin e)) ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_step_hyp_49114 : ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))).map (matrixMatrixDef_262 A.F (matrixDef_212 Unit (Fin e))) =
      (E.polynomialRingsDef_1168 (e + 1)).map (matrixDef_770 ((s : A.F), 1) (e + 1)) := by
    rw [coreArithmeticDef_2670, hσ, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_11344, polynomial_rings_eq_of_matrix_lem_176]
    simp [matrixDef_488]
  have hoff : E.MatrixLinearNs2764 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : ((coreArithmeticDef_2670 E s (e + 1)).map (matrixDef_274 A.F (wittSubspaceDef_200 e))).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (matrixDef_774 Unit (Fin e))) =
      coreArithmeticDef_2670 E s e := by
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (matrix_eq_lem_2650 e) (matrix_eq_lem_3002 e), CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      core_arithmetic_eq_lem_1238, coreArithmeticDef_2670, coreArithmeticDef_2670, hσ, hσ,
      CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (core_arithmetic_eq_lem_4642 _ _) (core_arithmetic_eq_lem_21394 _ _),
      CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1352 (core_arithmetic_eq_lem_4642 _ _) (core_arithmetic_eq_lem_21394 _ _),
      CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, core_arithmetic_eq_of_matrix_lem_860, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ConvexMeasureNs2026.Data2.det_eq_lem_368 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [core_arithmetic_eq_of_has_deriv_lem_2, h_step_hyp_49114, matrix_linear_exists_of_mvpoly_poly_lem_80, hcard] at h_eq_hyp_4572
  unfold ConvexMeasureReductionNs.deg_ne_lem
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
