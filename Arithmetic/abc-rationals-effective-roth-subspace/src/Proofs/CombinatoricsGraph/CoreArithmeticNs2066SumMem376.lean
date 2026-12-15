import Proofs.MatrixLinear.CoreArithmeticNs2066MatrixLinearNs2816
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs2066

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ExplicitBounds.CoreArithmeticNs3958

private theorem sum_mem_lem_376 (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    mass_2 n κ a = κ * ∑ l ∈ Finset.range n, (core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) := by
  simp only [Heights.mass_2, Heights.core_arithmetic_eq_of_matrix_lem_476, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def IsCombinatoricsGraphLePred72 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → IsConvexMeasureLePred8 a a' →
    0 ≤ mass_2 n κ a - mass_2 n κ a' ∧ mass_2 n κ a - mass_2 n κ a' ≤ n * κ

theorem sum_le_lem_1404 : IsCombinatoricsGraphLePred72 := by
  intro n κ a a' hκ hi
  simp only [sum_mem_lem_376]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((core_arithmetic_eq_of_matrix_lem_476 a l : ℝ) - core_arithmetic_eq_of_matrix_lem_476 a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def IsCombinatoricsGraphLePred64 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ}
        (S : CoreArithmeticNs1672 d n) (s : ℤ × ℤ),
    A.ConvexMeasureReductionNs2 y → F.MatrixLinearNs106 s → A.ConvexMeasureReductionNs2 (F.IsAbsExistsPred8 s) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (F.IsAbsExistsPred8 s) (k * ρ) ∧
        (F.IsAbsExistsPred8 s).integrable_integral_eq_of_tendsto_lem = k * y.integrable_integral_eq_of_tendsto_lem ∧
      d.D (F.IsAbsExistsPred8 s) ≤ F.matrixLinearDef_434 S + (k * ρ : ℝ) ^ 2 * ht s

theorem combinatorics_graph_eq_lem_524 : IsCombinatoricsGraphLePred64 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := matrix_linear_eq_lem_874 F s hs
  have hR : F.convexMeasureDef_222.PolynomialRingsNs1248 = k * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.witt_subspace_eq_lem_1032]
  have hz : ∀ v, F.convexMeasureDef_222.z v = A.matrix_linear_eq_lem_120 (F.translation v) y := F.prop_fld_1264
  refine ⟨MatrixLinearNs110.witt_subspace_eq_lem_3204 F.convexMeasureDef_222.toData2 F.convexMeasureDef_222.fin (primeDef s), hR ▸ WittSubspaceNs838.convex_measure_eq_lem_882 F.convexMeasureDef_222 hoff,
    ?_, ?_⟩
  · simp [MatrixLinearNs2816.IsAbsExistsPred8, WittSubspaceNs838.sum_eq_lem_2154 F.convexMeasureDef_222 hoff, hz, ConvexMeasureNs210.convex_measure_eq_lem_6816]
  · have h := S.finrank_lt_lem_104.val_fld_4722 F.convexMeasureDef_222 s hs.1 hoff
    simp only [hz, d.convex_measure_eq_lem_2552 _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.convex_measure_eq_lem_4866] at h
    simp only [MatrixLinearNs2816.IsAbsExistsPred8, MatrixLinearNs2816.matrixLinearDef_434]
    push_cast at h ⊢
    linarith

private theorem sum_mem_lem_420 {A : MatrixLinearNs110} {σ : Type} [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.convexMeasureDef_222.MatrixLinearNs2764 (primeDef s)) :
    norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s).matrix_linear_eq_lem_3254 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.convexMeasureDef_222.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (F.convexMeasureDef_222.polynomialRingsDef_1168 (e + 1)) -
        (2 * F.convexMeasureDef_222.PolynomialRingsNs1248 + 1) * ∑ v, (F.convexMeasureDef_222.z v).integrable_integral_eq_of_tendsto_lem - F.convexMeasureDef_222.PolynomialRingsNs1248 * (F.convexMeasureDef_222.PolynomialRingsNs1248 + 1) * A.M.mass_2 -
        (∑ v, (F.convexMeasureDef_222.z v).integrable_integral_eq_of_tendsto_lem) ^ 2 := by
  have hlg := ConvexMeasureNs2026.Data2.sum_mem_lem_1246 F.convexMeasureDef_222.toData2 hs.1
  have h_eq_hyp_8354 := ConvexMeasureNs2026.Data2.sum_eq_lem_2154 F.convexMeasureDef_222.toData2 hs.1
  rw [ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 F.convexMeasureDef_222.toData2 hs] at hlg h_eq_hyp_8354
  have hm : mass_2 (A.M.Sub Unit) = 1 := A.mass
  rw [FilteredRingGrading.convex_measure_eq_lem_4926 hm, MatrixLinearNs2816.IsAbsExistsPred8, h_eq_hyp_8354]
  linarith

def IsCombinatoricsGraphEqPred6 : Prop :=
  ∀ {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_228} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : MatrixLinearNs2816 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.MatrixLinearNs106 s →
        F.MatrixLinearNs106 s' → norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s').matrix_linear_eq_lem_3254

theorem combinatorics_graph_le_lem_3082 : IsCombinatoricsGraphEqPred6 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s).matrix_linear_eq_lem_3254 := dist_nonneg
  have h₀' : 0 ≤ norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 s').matrix_linear_eq_lem_3254 := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, sum_mem_lem_420 F s (matrix_linear_eq_lem_874 F s hs),
    sum_mem_lem_420 F s' (matrix_linear_eq_lem_874 F s' hs')]

end ExplicitBounds.CoreArithmeticNs2066
