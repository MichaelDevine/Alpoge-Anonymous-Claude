module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeSumProd20
public import Proofs.MatrixLinear.AnalyticZeroFreeValuesMatrixLinearIff

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370 CoreArithmeticVecNs

theorem matrix_inj_sum_eq_lem_2 {A : MatrixLinearNs110} {k : ℕ} (hk : 1 ≤ k) (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    ∃ MatrixLinearNs556 : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) ℤ, Function.Injective MatrixLinearNs556.mulVec ∧
      IsAbsMatrixLePred (matrixMatrixDef_262 ℚ MatrixLinearNs556) ((2 * E.H) ^ (e + ∑ v, s v - 1)) ∧
      MatrixLinearNs110.IsAbsExistsPred156 MatrixLinearNs556 (MatrixLinearNs110.matrix_linear_prop_lem_1388 (polyDef_126 E s n e)
        (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2))) =
        polyDef_126 E s (n + 1) (e + ∑ v, s v) := by
  exact ⟨IsMatrixCoeffSumLePred2 E s e, inj_prop_of_sum_lem E h₀ he, sum_prop_lem_6 E hk he, sum_eq_lem_2504 E h₀ hW n he⟩

theorem sum_eq_lem_476 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : ℚ), (1 : ℚ)) (e + ∑ v, s v)) (polyDef_126 E s (n + 1) (e + ∑ v, s v)) =
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : ℚ), (1 : ℚ)) e) (polyDef_126 E s n e) := by
  have he0 : 0 < e := by omega
  have val_fld_4070 : 0 < e + ∑ v, s v := by omega
  have hc := coeff_sum_ne_zero_lem E h₀ (s := s)
  apply le_antisymm
  · rw [← sum_eq_lem_2504 E h₀ hW n he, MatrixLinearNs110.IsAbsExistsPred156, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro z hz
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at hz
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_24950, sum_eq_lem_2382, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [matrix_linear_eq_lem_2468 val_fld_4070, coeff_eq_lem_1022 _ he0 val_fld_4070]
      refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨(sumProdDef_20 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, matrix_linear_eq_lem_2468 he0]
      funext u
      simp
    · have hy := artin_galois_mem_lem_898 E hW n p ((ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((mvpolyPolySuppDef_44 s e (coreArithmeticDef_1212 E) p).coeff 0) (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (matrix_linear_le_of_sum_lem_10 E h₀ hW n he) hy)
      rw [matrix_linear_eq_lem_2468 val_fld_4070]
      convert hm using 1
      funext u
      simp [IsCoeffNatDegLtPred]
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
    have h1 := hx
    rw [← sum_eq_lem_1812 E s n e] at h1
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨((sumProdDef_20 E s).coeff 0)⁻¹ • arithmeticAction A.M.W (ConvexMeasureNs2026.matrixCoeffDef_6 (sumProdDef_20 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 h1), ?_⟩
    rw [map_smul, matrix_linear_eq_lem_2468 val_fld_4070, matrix_linear_eq_lem_2468 he0, coeff_eq_lem_1022 _ he0 val_fld_4070]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end AnalyticZeroFree
