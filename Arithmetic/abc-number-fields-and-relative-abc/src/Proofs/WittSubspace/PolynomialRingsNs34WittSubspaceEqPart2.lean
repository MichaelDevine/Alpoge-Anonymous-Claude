import Proofs.CoreArithmetic.PolynomialRingsNs34DiffDerivEqPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs3666 PlacedTensorLiouville.CoreArithmeticNs170.Sub PlacedTensorLiouville.Closed2

theorem witt_subspace_eq_lem_2566 : IsCoreArithmeticEqPred3012 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)
  set Z := T.coreArithmeticDef_804 ((G : ℝ) * padicValInt ℓ u)
      (A.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : ℚ), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)))
  have e0 : IsAbsExistsPred156 (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1)) = (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j) := by
    have q : primeDef ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [primeDef]
    have := WittSubspaceNs838.matrix_linear_eq_lem_11474 E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have h_padic_val_le_hyp : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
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
    refine (matrix_le_lem_6 _ ((A.IsPolynomialRingsExistsPred102 ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [witt_subspace_eq_of_matrix_lem_20 ℓ split, CoreArithmeticNs170.Sub.matrix_eq_lem_46, WittSubspaceNs806.ev, polynomial_rings_eq_of_matrix_lem_176]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← WittSubspaceNs806.ev, witt_subspace_eq_lem_3514]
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

end Arithmetic2.E.PolynomialRingsNs34
