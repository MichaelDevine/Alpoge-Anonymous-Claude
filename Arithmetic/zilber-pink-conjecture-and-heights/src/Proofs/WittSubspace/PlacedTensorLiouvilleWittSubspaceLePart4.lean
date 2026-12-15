module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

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
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.prop_fld_2220]
  have hC : ∀ S, P.IsPolynomialRingsExistsPred102 S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, FilteredRingGrading.convex_measure_ne_zero_lem_168], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, FilteredRingGrading.convex_measure_ne_zero_lem_168]
      split_ifs <;> simp
    · have hs := FilteredRingGrading.convex_measure_eq_lem_7182 (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (submodule_abs_le_lem_32 (R * q) (P.T.submodule_lt_lem_10 _ _ (hC _)) (P.T.prop_fld_1106 Unit (P.val_fld_6074 y).pt.2)).2
    (((submodule_abs_le_lem_32 _ (hC _) (hC _)).2 (P.IsPolynomialRingsExistsPred102.monotone hle)).trans ((P.prop_fld_572 y hfin).1 ⟨_, rfl⟩))
  rw [← core_arithmetic_eq_lem_15122 _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem padic_val_le_lem_12 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.IsPolynomialRingsExistsPred102 ℓ (sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j))).map (matrixDef_770 (u, u') e) ≤
      (A.pl ℓ).T.tensorPower (R * padicValInt ℓ u) ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [MatrixLinearNs110.witt_subspace_eq_lem_3514]
  rintro _ ⟨x, hx, rfl⟩
  refine WittSubspaceNs838.polynomial_rings_mem_lem_578 (i := ()) fun j => WittSubspaceNs838.matrix_linear_mem_lem_1678 (a := u ^ (j : ℕ)) ?_ _
  have hm := WittSubspaceNs838.matrix_mem_lem_148 (N := A.IsPolynomialRingsExistsPred102 ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [arithmeticAction, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      matrix_linear_iff_of_matrix_lem.1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu), deriv_coeff_nat_deg_le_lem_6] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (witt_subspace_le_lem_724 ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem padic_val_le_lem_28 (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) (e : ℕ) :
    (A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 e)).map (matrixDef_770 p e) ≤ (A.pl ℓ).T.tensorPower (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).val_fld_6074 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.polynomialRingsDef_1168 e ≤
      IsAbsExistsPred156 (matrixDef_736 (E.submoduleZmodDef_2 v) e) (sum_eq_of_has_deriv_lem fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [IsAbsExistsPred156, WittSubspaceNs838.matrix_mem_lem_134, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).monotone hG)) ?_
  rw [MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_20 ℓ (WittSubspaceNs838.matrix_linear_eq_of_matrix_det_lem_122 (E.one v) e), matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_176]
  exact padic_val_le_lem_12 ℓ (E.fin v) (WittSubspaceNs838.matrix_linear_ne_zero_lem_648 E hp v) _ _ e

theorem padic_val_sum_le_of_matrix_det_lem (d : ConvexMeasureNs62 A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ (A.pl ℓ).T.tensorPower ϑ n.pt.1) :
    ϑ * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 t S) - A.primePrimeDef_26 ℓ (IsAbsExistsPred156 t S) n ≤ A.matrixMatrixPrimeDef_2 ℓ t S := by
  have hP := (A.prop_fld_224 ℓ (IsAbsExistsPred156 t S)).1
  have hX := A.convex_measure_eq_of_matrix_lem_88 ℓ t S
  have hn := tendsto_mem_lem_8 ϑ n.pt.2
  have key := convex_measure_le_lem_3020 hP hn (φ := 0) (by rwa [Closed2.matrix_mem_lem_262])
    (by rwa [neg_zero, convex_measure_mem_lem_46 hP.1]) (MatrixLinearNs110.log_ne_zero_of_matrix_lem ℓ (d.summable t S hS))
  rw [Closed2.IsArtinGaloisLtPred2, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, convex_measure_eq_lem_7230 hP n.pt.2, (A.prop_fld_224 ℓ _).2] at key
  delta MatrixLinearNs110.primePrimeDef_26; rw [MatrixLinearNs110.matrixMatrixPrimeDef_2]; linarith

theorem padic_val_le_lem_8 (d : ConvexMeasureNs62 A) (hp : E.MatrixLinearNs2764 (primeDef p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (E.u v p) * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)) -
      A.primePrimeDef_26 ℓ (IsAbsExistsPred156 (matrixDef_770 p e) (E.polynomialRingsDef_1168 e)) ((A.pl ℓ).nu_2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.matrixMatrixPrimeDef_2 ℓ (matrixDef_770 p e) (E.polynomialRingsDef_1168 e) := by
  refine padic_val_sum_le_of_matrix_det_lem ℓ d (MatrixLinearNs110.witt_subspace_le_lem_1076 E.toData2 E.fin e) ?_
  rw [(A.pl ℓ).convex_measure_eq_lem_2114, ← core_arithmetic_eq_lem_15122 _ _ ((A.pl ℓ).T.prop_fld_1106 Unit ((A.pl ℓ).val_fld_6074 _).pt.2), FilteredRingGrading.integral_le_lem_12]
  convert padic_val_le_lem_28 ℓ E hp v e using 2
  push_cast
  ring

theorem padic_val_log_abs_le_lem (u : ℤ) (y z : A.M.F) :
    |A.padicValLogPrimeDef ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).abs_le_lem_1136 y ((A.pl ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).abs_eq_zero_lem_38, FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884] at h1
  rw [MatrixLinearNs110.padicValLogPrimeDef, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end WittSubspaceNs838
end PlacedTensorLiouville
