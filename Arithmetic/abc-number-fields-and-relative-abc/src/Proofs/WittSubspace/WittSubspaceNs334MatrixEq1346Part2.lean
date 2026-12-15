import Proofs.WittSubspace.WittSubspaceNs334Matrix622Part2
import Proofs.WittSubspace.WittSubspaceNs334ConvexMeasureEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace WittSubspaceNs240
open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 ConvexMeasureNs2026 PlacedTensorLiouville.WittSubspaceNs838

variable (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_eq_lem_1346 : A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (CoreArithmeticNs1216.core_arithmetic_eq_lem_12322 CoreArithmeticNs1216.convex_measure_eq_zero_lem_876 (A.B.prop_fld_224 ℓ ⊥).1 bot_le
    (by rw [(A.B.prop_fld_224 ℓ ⊥).2, CoreArithmeticNs1216.core_arithmetic_eq_zero_lem_786, ConvexMeasureNs826.convex_measure_eq_zero_lem_754])).symm

theorem witt_subspace_eq_of_matrix_lem_24 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t)) = (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t := by
  refine le_antisymm ?_ (WittSubspaceNs1064.convex_measure_eq_of_matrix_lem_88 A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      matrixMatrixDef_262 A.F (a * b) = matrixMatrixDef_262 A.F a * matrixMatrixDef_262 A.F b :=
          fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : matrixMatrixDef_262 A.F s * matrixMatrixDef_262 A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - matrixMatrixDef_262 A.F t * matrixMatrixDef_262 A.F s = matrixMatrixDef_262 A.F (1 - t * s) := by
    rw [← mul,
      ← show matrixMatrixDef_262 A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [core_arithmetic_eq_of_matrix_lem_616 h', core_arithmetic_eq_of_matrix_lem_616 h, A.B.core_arithmetic_eq_of_matrix_prime_lem_12, e, ← top_inf_eq (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ ⊥), A.B.core_arithmetic_eq_of_matrix_prime_lem_12,
      matrix_eq_lem_1346]
  exact inf_le_inf_right _ inf_le_right

theorem witt_subspace_le_lem_724 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) (q : ℕ) (R j : ℝ) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (j * q) (A.B.IsPolynomialRingsExistsPred102 ℓ (z.step (R - j))) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (R * q) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast,
          mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.IsPolynomialRingsExistsPred102 ℓ S ∈ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.C Unit := fun S => (A.B.prop_fld_224 ℓ S).1.1
  have lub := ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).prop_fld_572 _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, core_arithmetic_eq_lem_15122 _ _ (mem _),
    submodule_abs_le_lem_32 _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.submodule_lt_lem_10 _ _ (mem _)) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_1106 _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 _).pt.2)]
  refine le_trans ((submodule_abs_le_lem_32 _ (mem _) (mem _)).2 ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono step)) ?_
  rwa [A.B.prop_fld_2220]

theorem padic_val_le_lem_12 {z : A.M.F} (hz : A.ConvexMeasureReductionNs2 z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.IsPolynomialRingsExistsPred102 ℓ (sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j))).map (matrixDef_770 (u, u') e) ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (R * padicValInt ℓ u) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine polynomial_rings_mem_lem_578 (i := ()) fun j => matrix_linear_mem_lem_1678 (a := u ^ (j : ℕ)) (witt_subspace_le_lem_724 A ℓ hz _ R j ?_) _
  rw [WittSubspaceNs1064.witt_subspace_eq_lem_3514] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.IsPolynomialRingsExistsPred102 ℓ (z.step (R - j))).1 :=
    core_arithmetic_iff_lem_32.1 (core_arithmetic_iff_lem_1006.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.coeffAbsSumDef ℓ _ (A.B.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact matrix_mem_lem_148 coord _

variable {A} {k : ℕ} (E : A.B.WittSubspaceNs624 k) {p : ℤ × ℤ}

theorem witt_subspace_ne_zero_lem_216 (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) :
    matrixDef_622 E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((matrixDef_622 E v p : ℤ) : A.F) = E.matrix_linear_prop_of_mvpoly_poly_lem_16 v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [matrixDef_622, ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast, matrixMatrixDef_262]
    rw [← cast, h, Int.cast_zero])

theorem padic_val_le_lem_28 (hp : E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 e)).map (matrixDef_770 p e) ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower (E.R v * padicValInt ℓ (matrixDef_622 E v p))
      ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.polynomialRingsDef_1168 e ≤
      (sum_eq_of_has_deriv_lem fun j : Fin e => (E.z v).step (E.R v - j)).map (matrixMatrixDef_262 A.F (matrixDef_736 (E.submoduleZmodDef_2 v) e)) := by
    rw [show matrixMatrixDef_262 A.F (matrixDef_736 (E.submoduleZmodDef_2 v) e) = matrixDef_736 (matrixMatrixDef_262 A.F (E.submoduleZmodDef_2 v)) e from
      polynomial_rings_eq_of_matrix_lem_174 (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (matrix_le_lem_6 _ ((A.B.IsPolynomialRingsExistsPred102 ℓ).mono le)).trans ?_
  rw [witt_subspace_eq_of_matrix_lem_24 A ℓ (matrix_linear_eq_of_matrix_det_lem_122 (E.one v) e), matrix_eq_lem_46, polynomial_rings_eq_of_matrix_lem_176]
  exact padic_val_le_lem_12 A ℓ (E.fin v) (witt_subspace_ne_zero_lem_216 E hp v) _ _ e

variable (A)

theorem padic_val_sum_le_of_matrix_det_lem {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S)
    {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.tensorPower ϑ n.pt.1) :
    ϑ * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t)) - A.B.primePrimeDef_26 ℓ (S.map (matrixMatrixDef_262 A.F t)) n ≤
        (A.B.matrixMatrixPrimeDef ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.prop_fld_224 ℓ (S.map (matrixMatrixDef_262 A.F t))
  have low := convex_measure_le_lem_3020 (φ := 0) pure (tendsto_mem_lem_8 ϑ n.pt.2) (h.trans_eq (CoreArithmeticNs170.Sub.matrix_mem_lem_262 _).symm)
    (by rw [neg_zero, convex_measure_mem_lem_46 pure.1]; exact WittSubspaceNs1064.convex_measure_eq_of_matrix_lem_88 A ℓ t S)
    (WittSubspaceNs1064.log_ne_zero_of_matrix_lem A ℓ (A.dg.summable t S hS))
  have shift := convex_measure_eq_lem_7230 pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, IsArtinGaloisLtPred2, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.convex_measure_eq_zero_lem_766 (WittSubspaceNs1064.convex_measure_eq_of_matrix_lem_88 A ℓ t S), ENNReal.toReal_zero] at low
  rw [CoreArithmeticNs2482.primePrimeDef_26, CoreArithmeticNs2482.matrixMatrixPrimeDef]
  linarith

end WittSubspaceNs240

open CoreArithmeticNs170 CoreArithmeticNs170.Sub Closed2 WittSubspaceNs240 in
theorem witt_subspace_eq_lem_1322 : WittSubspaceNs240 := by
  intro A k E ℓ p v e hp
  refine padic_val_sum_le_of_matrix_det_lem A ℓ (WittSubspaceNs1064.witt_subspace_le_lem_1076 E e) ((padic_val_le_lem_28 ℓ E hp v e).trans_eq ?_)
  rw [Place.convex_measure_eq_lem_2114, ← core_arithmetic_eq_lem_15122 _ _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.prop_fld_1106 _ ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).val_fld_6074 _).pt.2), FilteredRingGrading.integral_le_lem_12,
      NNReal.coe_natCast]
  congr 1
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
