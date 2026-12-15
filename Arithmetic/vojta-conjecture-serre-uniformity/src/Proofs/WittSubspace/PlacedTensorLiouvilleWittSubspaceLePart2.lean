module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub Closed2
variable {A : MatrixLinearNs110} (ℓ : Nat.Primes)

theorem witt_subspace_le_lem_724 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.tensorPower (j * q) (A.IsPolynomialRingsExistsPred102 ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.tensorPower (R * q) ((A.pl ℓ).val_fld_6074 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.IsPolynomialRingsExistsPred102 ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.prop_fld_224 ℓ S).1.1
  have lub := ((A.pl ℓ).prop_fld_572 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, core_arithmetic_eq_lem_15122 _ _ (mem _),
    submodule_abs_le_lem_32 _ ((A.pl ℓ).T.submodule_lt_lem_10 _ _ (mem _)) ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 _).pt.2)]
  refine le_trans ((submodule_abs_le_lem_32 _ (mem _) (mem _)).2 ((A.IsPolynomialRingsExistsPred102 ℓ).mono step)) ?_
  rwa [A.prop_fld_2220]

theorem padic_val_le_lem_12 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.IsPolynomialRingsExistsPred102 ℓ (sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j))).map (matrixDef_770 (u, u') e) ≤
      (A.pl ℓ).T.tensorPower (R * padicValInt ℓ u) ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine polynomial_rings_mem_lem_578 (i := ()) fun j => matrix_linear_mem_lem_1678 (a := u ^ (j : ℕ)) (witt_subspace_le_lem_724 ℓ hz _ R j ?_) _
  rw [witt_subspace_eq_lem_3514] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.IsPolynomialRingsExistsPred102 ℓ (z.step (R - j))).1 :=
    core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrix_mem_lem_148 coord _

variable {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem padic_val_le_lem_28 (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) (e : ℕ) :
    (A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 e)).map (matrixDef_770 p e) ≤ (A.pl ℓ).T.tensorPower (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.polynomialRingsDef_1168 e ≤ IsAbsExistsPred156 (matrixDef_736 (E.submoduleZmodDef_2 v) e) (sum_eq_of_has_deriv_lem fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [IsAbsExistsPred156, matrix_mem_lem_134, ← E.cast]
    exact iInf_le _ v
  refine (matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).mono le)).trans ?_
  rw [witt_subspace_eq_of_matrix_lem_20 ℓ (matrix_linear_eq_of_matrix_det_lem_122 (E.one v) e), matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_176]
  exact padic_val_le_lem_12 ℓ (E.fin v) (matrix_linear_ne_zero_lem_648 E hp v) _ _ e

theorem padic_val_sum_le_of_matrix_det_lem (d : ConvexMeasureNs62 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ (A.pl ℓ).T.tensorPower ϑ n.pt.1) :
    ϑ * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) - A.primePrimeDef_26 ℓ (IsAbsExistsPred156 t S) n ≤ A.matrixMatrixPrimeDef_2 ℓ t S := by
  obtain ⟨pure, rk⟩ := A.prop_fld_224 ℓ (IsAbsExistsPred156 t S)
  have low := convex_measure_le_lem_3020 (φ := 0) pure (tendsto_mem_lem_8 ϑ n.pt.2) (h.trans_eq (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).symm)
    (by rw [neg_zero, convex_measure_mem_lem_46 pure.1]; exact A.convex_measure_eq_of_matrix_lem_88 ℓ t S) (log_ne_zero_of_matrix_lem ℓ (d.summable t S hS))
  have shift := convex_measure_eq_lem_7230 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, IsArtinGaloisLtPred2, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 (A.convex_measure_eq_of_matrix_lem_88 ℓ t S), ENNReal.toReal_zero] at low
  rw [primePrimeDef_26, matrixMatrixPrimeDef_2]
  linarith

theorem padic_val_le_lem_8 (d : ConvexMeasureNs62 A) (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (E.u v p) * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)) -
      A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)) ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p e) (E.polynomialRingsDef_1168 e) := by
  refine padic_val_sum_le_of_matrix_det_lem ℓ d (witt_subspace_le_lem_1076 _ E.fin e) ((padic_val_le_lem_28 ℓ E hp v e).trans_eq ?_)
  rw [Place.convex_measure_eq_lem_2114, ← core_arithmetic_eq_lem_15122 _ _ ((A.pl ℓ).T.prop_fld_1106 _ ((A.pl ℓ).val_fld_6074 _).pt.2), FilteredRingGrading.integral_le_lem_12, NNReal.coe_natCast]
  congr 1
  ring

theorem padic_val_log_abs_le_lem (u : ℤ) (y z : A.M.F) :
    |A.padicValLogPrimeDef ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  have h := (A.pl ℓ).abs_le_lem_1136 y ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [Place.abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, NNReal.coe_natCast] at h
  rw [padicValLogPrimeDef, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end WittSubspaceNs838
end PlacedTensorLiouville
