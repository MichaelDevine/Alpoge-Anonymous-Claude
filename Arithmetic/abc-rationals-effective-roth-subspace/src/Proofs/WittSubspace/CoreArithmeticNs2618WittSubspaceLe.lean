import Proofs.CoreArithmetic.CoreArithmeticNs2618LogPrime4
import Proofs.WittSubspace.WittSubspaceNs806Shift
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs2618
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666 PlacedTensorLiouville.CoreArithmeticNs170.Sub PlacedTensorLiouville.Closed2

theorem witt_subspace_le_lem_1336 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) (s : ℤ) (j : ℕ) (hk : 2 ≤ k)
    (hs : E.MatrixLinearNs2764 ((s : ℚ), 1)) :
    E.polynomialRingsDef_1168 (j + 1) ≤ IsAbsExistsPred156 (ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1))
      (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin (j + 1) => (E.convex_measure_eq_lem_120 ((s : ℚ),
        1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)) := by
  set g : Matrix (Fin 2) (Fin 2) ℚ := matrixMatrixDef_262 ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matrixMatrixDef_262, Matrix.det_fin_two]
  have pt : matrixMatrixDef_62 g = ((s : ℚ), 1) := by simp [hg, matrixMatrixDef_262, matrixMatrixDef_62]
  have idx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - j) = j + 1 := by
    rw [Data2.IsArtinGaloisLtPred2, show ((E.PolynomialRingsNs1248 : ℝ) - j : ℝ) = ((E.PolynomialRingsNs1248 - j : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
    omega
  have mvpoly_poly_ideal_eq_zero_lem_10 := CoreArithmeticNs112.matrix_linear_eq_of_matrix_det_lem_156 E.toData2 hk det (pt ▸ hs) ((E.PolynomialRingsNs1248 : ℝ) - j) (j + 1)
  rw [pt, E.convex_measure_ne_zero_lem_170 hs,
    show E.matrixLinearDef_38.step ((E.PolynomialRingsNs1248 : ℝ) - j) = E.matrixLinearDef_1052 (j + 1) from congrArg E.matrixLinearDef_1052 idx] at mvpoly_poly_ideal_eq_zero_lem_10
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1)) ≤ (E.matrixLinearDef_1052 (j + 1)).mvpoly_poly_ideal_eq_zero_lem_10 g (j + 1) :=
    le_iSup_of_le (j + 1)
      (by rw [one, CoreArithmeticNs170.Sub.matrix_eq_lem]; exact matrix_le_lem_8 _ (E.matrix_linear_ne_zero_lem_210 le_rfl))
  have unit := (det_ne_zero_of_matrix_lem_50 det (j + 1)).isUnit
  rw [IsAbsExistsPred156, WittSubspaceNs838.matrix_mem_lem_134, ← hg]
  have back : E.polynomialRingsDef_1168 (j + 1) =
      ((E.polynomialRingsDef_1168 (j + 1)).tensorLiouvilleDef_10 (matrixDef_736 g (j + 1))).map (matrixDef_736 g (j + 1)) := by
    rw [matrix_linear_eq_of_matrix_lem_1352 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
      submodule_matrix_abs_lt_lem, Matrix.mul_nonsing_inv _ unit, matrix_eq_lem_2506]
  refine back.le.trans (matrix_le_lem_6 _ ((low.trans mvpoly_poly_ideal_eq_zero_lem_10).trans (convex_measure_le_lem_480 fun i => FilteredRingGrading.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem padic_val_le_of_prime_lem_4 {A : MatrixLinearNs110} {k : ℕ} (E : WittSubspaceNs624 A k) (ℓ : Nat.Primes) (s u : ℤ)
    (j G : ℕ) (hk : 2 ≤ k) (hs : s ≠ 0) (hu : u ∣ s) (h₀ : E.MatrixLinearNs2764 (0, 1))
      (hs' : E.MatrixLinearNs2764 ((s : ℚ), 1)) :
    (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
        ((A.pl ℓ).T.coreArithmeticDef_804 ((G : ℝ) * padicValInt ℓ u)
          (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)))) ≤
      A.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit :=
    fun i => (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)
  set Z := T.coreArithmeticDef_804 ((G : ℝ) * padicValInt ℓ u)
    (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)))
  have e0 : IsAbsExistsPred156 (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
    have q : primeDef ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [primeDef]
    have := WittSubspaceNs838.matrix_linear_eq_lem_11474 E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_padic_val_le_hyp : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hu)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.tensorPower ((i : ℕ) * padicValInt ℓ s) (A.IsPolynomialRingsExistsPred102 ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.prop_fld_224 ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.tensorPower ((i : ℕ) * padicValInt ℓ s) (A.IsPolynomialRingsExistsPred102 ℓ (V i)) ≤ A.IsPolynomialRingsExistsPred102 ℓ (V i) := by
        have := convex_measure_le_lem_3892 (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
          (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [convex_measure_mem_lem_46 hC.1] at this
      refine h1.trans ((A.IsPolynomialRingsExistsPred102 ℓ).mono (FilteredRingGrading.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((submodule_abs_le_lem_32 _ hC.1 convex_measure_le_lem_3976).2 hC.2.1).trans (convex_measure_le_lem_3892 ?_ convex_measure_le_lem_3976)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1)) ≤ Z := by
    have split := WittSubspaceNs838.matrix_linear_eq_of_matrix_det_lem_122 (g := !![1, -s; 0, 1])
      (by simp [Matrix.det_fin_two]) (j + 1)
    refine (matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).mono (witt_subspace_le_lem_1336 E s j hk hs'))).trans ?_
    rw [witt_subspace_eq_of_matrix_lem_20 ℓ split, CoreArithmeticNs170.Sub.matrix_eq_lem_46, WittSubspaceNs806.ev, polynomial_rings_eq_of_matrix_lem_176]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add]
    rw [← WittSubspaceNs806.ev, witt_subspace_eq_lem_3514]
    refine WittSubspaceNs806.witt_subspace_le_of_matrix_lem_16 _ _ fun i => ?_
    rw [WittSubspaceNs806.witt_subspace_eq_lem_2214, A.coeffAbsSumDef ℓ _ (A.prop_fld_224 ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      WittSubspaceNs806.padic_val_eq_lem_28 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j))) Z
      ≤ T.rel (A.IsPolynomialRingsExistsPred102 ℓ (IsAbsExistsPred156 (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))))
          ((A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) +
        T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (E.polynomialRingsDef_1168 (j + 1))).map (WittSubspaceNs806.ev 0 (j + 1))) Z := by
        rw [e0]
        exact CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _
    _ = A.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) := by
        rw [T.convex_measure_eq_zero_lem_766 key, add_zero]
        rfl

end ExplicitBounds.CoreArithmeticNs2618
