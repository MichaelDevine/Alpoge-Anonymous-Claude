module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleComplexAnalyticMemPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoeffSum2Part2
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearIff

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756

open PlacedTensorLiouville

namespace MatrixLinearNs2214

section WittSubspaceWeightsNs4
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem submodule_le_lem_222 {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem U e ≤ ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem U' e := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  simp only [ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem] at hx ⊢
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx ⊢
  exact fun j => CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (hU j) (hx j)

theorem matrix_linear_le_of_matrix_lem_8 (g : Matrix (Fin 2) (Fin 2) K) {U U' : ℕ → M.Sub Unit} (hU : ∀ j, U j ≤ U' j) (e : ℕ) :
    ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 g U e ≤ ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 g U' e :=
  CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (submodule_le_lem_222 hU e)

theorem matrix_linear_eq_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 g (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
  have hf : ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem (fun _ => (⊤ : M.Sub Unit)) e = ⊤ := by
    apply top_unique
    rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x _
    simp only [ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem]
    rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502]
    intro j
    rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_212]
    exact Submodule.mem_top
  show (ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem _ e).map (ConvexMeasureNs2026.matrixDef_736 g e) = ⊤
  rw [hf, ConvexMeasureNs2026.MatrixLinearNs2790.matrix_linear_eq_of_det_lem_10 hg, CoreArithmeticNs170.Sub.matrix_mem_lem]

theorem matrix_linear_eq_lem_13534 {U : ℕ → M.Sub Unit} {q : ℕ} (hU : ∀ j < q, U j = ⊥) :
    ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem U q = ⊥ := by
  apply le_bot_iff.mp
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  simp only [ConvexMeasureNs2026.MatrixLinearNs1020.complex_analytic_mem_lem] at hx
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
  funext j
  have := hx j
  rw [hU j j.2, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at this
  exact congrFun this ()

theorem matrix_linear_le_of_matrix_det_lem_48 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit} {m e e' e'' : ℕ}
    (hU : ∀ j, U (j + m) = ⊤) (Q : K[X]) (hQ : Q.natDegree + e ≤ e') (he : e'' = e' + m) :
    (⊤ : M.Sub (Fin e)).map (ConvexMeasureNs2026.matrixCoeffDef_6 (ConvexMeasureNs2026.matrixMatrixDef_274 g 0 ^ m * Q) e e'') ≤ ConvexMeasureNs2026.MatrixLinearNs1020.coreArithmeticDef_22 g U e'' := by
  rw [← ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (ConvexMeasureNs2026.matrixMatrixDef_274 g 0 ^ m) hQ e'', ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_top).trans ?_
  rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, AnalyticZeroFree.matrix_linear_eq_of_matrix_det_lem_112 hg m U e' e'' he]
  have : (fun j => U (j + m)) = fun _ => ⊤ := funext hU
  rw [this, matrix_linear_eq_of_matrix_det_lem hg]

theorem matrix_linear_eq_zero_of_matrix_lem {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (x : Fin n → M.W) (hx : arithmeticAction M.W B x = 0) : x = 0 := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit B.det := by
    rw [Matrix.det_of_lowerTriangular B (by intro i j hij; exact hB i j (OrderDual.toDual_lt_toDual.mp hij))]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  calc x = arithmeticAction M.W (B⁻¹ * B) x := by rw [Matrix.nonsing_inv_mul B diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_248]
    _ = 0 := by rw [core_arithmetic_eq_lem_24950, hx, map_zero]

theorem matrix_linear_eq_zero_of_matrix_det_lem_28 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q N : ℕ)
    (hN : N = 0 + ∑ _v : Fin k, q) (x : Fin N → M.W) (hx : ∀ v, arithmeticAction M.W (ConvexMeasureNs2026.matrixMatrixDef_86 (g v) q N) x = 0) :
    x = 0 := by
  subst hN
  obtain ⟨-, det_exists_lem_30⟩ := ConvexMeasureNs2026.matrix_sum_prop_of_det_lem (M := M) g hg IsMatrixLePred24 (fun _ => q) 0
  have matrix_eq_zero_lem_168 : arithmeticAction M.W (fun (i : Σ _v : Fin k, Fin q) (j : Fin (0 + ∑ _v : Fin k, q)) =>
      ConvexMeasureNs2026.matrixMatrixDef_86 (g i.1) q (0 + ∑ _v : Fin k, q) i.2 j) x = 0 := by
    funext ⟨v, i⟩
    have := congrFun (hx v) i
    simp only [matrix_sum_iff_lem_12, Pi.zero_apply] at this ⊢
    exact this
  have key : ∀ S T : M.Sub (Fin (0 + ∑ _v : Fin k, q)), S = T → x ∈ S.1 → x ∈ T.1 := fun S T e hS => e ▸ hS
  have hm := key _ _ det_exists_lem_30 (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mpr (by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]; exact matrix_eq_zero_lem_168))
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6] at hm
  obtain ⟨y, -, rfl⟩ := hm
  funext j
  simp [matrix_sum_iff_lem_12]

end WittSubspaceWeightsNs4

end MatrixLinearNs2214

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2756
