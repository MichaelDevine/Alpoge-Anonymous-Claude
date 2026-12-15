module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
import Proofs.CoreArithmetic.MatrixLinearNs344ZmodEq362
import Proofs.CoreArithmetic.MatrixLinearNs344CoreArithmeticNs1918

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem ConvexMeasureNs512.convex_measure_eq_lem_1400 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) (G : CoreArithmeticNs506 M)
    (hG : ∀ i : ℤ, G.suppSumProdDef i = (L (0 : K)).step (i / p ^ j) ∧ G.core_arithmetic_le_lem_36 i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (L (0 : K)) (L OnePoint.infty) :=
    MatrixLinearNs344.zmod_eq_lem_362 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).schemes_curves_eq_lem_2 {a} = 0 := MatrixLinearNs344.zmod_eq_lem_362 (K := K) p ▸ ha (0 : ZMod p)
  let S : MatrixLinearNs344.ConvexMeasureNs860 M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => ConvexMeasureNs826.convex_measure_eq_lem_2758 matrix_linear_eq_lem_3368 (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.convex_measure_eq_lem_1400 p rfl ha₀ (v := (1, 1)) (by simp) (MatrixLinearNs344.core_arithmetic_le_lem_2512 p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem convex_measure_le_lem_2534 (G : CoreArithmeticNs506 M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K 1 1 n)) ≤ P (j - n) :=
  ⟨MatrixLinearNs344.core_arithmetic_prop_lem_2184 G anti h, MatrixLinearNs344.core_arithmetic_prop_lem_390 G h⟩
end PlacedTensorLiouville.MatrixLinearNs370
