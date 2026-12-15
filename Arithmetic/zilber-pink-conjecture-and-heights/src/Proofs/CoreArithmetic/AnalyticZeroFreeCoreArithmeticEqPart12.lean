module

public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic2710
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart20

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

variable {A : MatrixLinearNs110} {k : ℕ}

theorem core_arithmetic_eq_zero_lem_252 (e : ℕ) : matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.artinGaloisDef_50 ℤ e 0) = ConvexMeasureNs2026.matrixDef_770 ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [ConvexMeasureNs2026.artinGaloisDef_50, ConvexMeasureNs2026.matrixDef_770, h]
  · simp [ConvexMeasureNs2026.artinGaloisDef_50, ConvexMeasureNs2026.matrixDef_770, h, zero_pow h]

theorem sum_eq_lem_1818 (E : MatrixLinearNs110.WittSubspaceNs624 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.ConvexMeasureNs104 (polyDef_126 E s n e) :=
  MatrixLinearNs110.matrix_linear_eq_lem_3860 fun v => MatrixLinearNs110.matrix_eq_lem_2464 _ (MatrixLinearNs110.matrix_linear_prop_lem_1896 fun _ => (E.fin v).2 _)

theorem log_sum_le_lem_14 (d : ConvexMeasureNs62 A) (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : CoreArithmeticNs3414 E s W) {N : ℕ} (hN : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (E.z v) (N * s v)) (t : ℕ) :
    d.deg (polyDef_126 E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (polyDef_126 E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := log_sum_le_lem_44 d (q := sg) (r := 3 * sg + 1) (by omega)
    (sum_eq_lem_1818 E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := artin_galois_eq_lem_1186 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have IsPolyCoeffNatDegLePred6 : d.deg (coreArithmeticDef_298 sg (polyDef_126 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (polyDef_126 E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (convexMeasureDef_810 i (polyDef_126 E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.convex_measure_eq_lem_120 (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := artin_galois_eq_lem_1186 E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := sum_le_lem_842 E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [convexMeasureDef_810, MatrixLinearNs110.IsAbsExistsPred156, hte, core_arithmetic_eq_zero_lem_252, matrix_linear_eq_of_mvpoly_poly_lem_12]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [IsPolyCoeffNatDegLePred6, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end AnalyticZeroFree
