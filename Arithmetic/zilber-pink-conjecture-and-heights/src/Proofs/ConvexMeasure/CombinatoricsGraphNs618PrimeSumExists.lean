module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart10

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

structure IsPrimeSumExistsPred8 (n : ℕ) (E₁ E₂ : towerBound → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : CurveReduction p W.M
  convex_measure_eq_lem_2858 : η.ConvexMeasureNs310
  prop_fld_542 : ∀ s : OnePoint (AlgClosureLoc6 p), ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (η.convex_measure_eq_lem_120 s)
  zmod_le_fld_6 : ∀ s : OnePoint (ZMod p), dist (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) (zmodDef_164 PolynomialRingsNs2078 n A C E₁ E₂ s) ≤ ε
  val_fld_1668 : ∀ (a c : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → ∀ (v : OnePoint (ZMod p)) (L L' : towerBound → ZMod (p ^ n)),
    ConvexMeasureNs2250 E₁ E₂ v L L' →
    matrixMatrixDef_4 p n (a + c) C + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
        δ * (√(matrixMatrixDef_4 p n a a) + √(matrixMatrixDef_4 p n c c)) ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 PolynomialRingsNs2078 n a L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n c L')) η
  pos : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η
  neg : ∀ B : WittSubspaceNs122, -mass_2 p n A - mass_2 p n C - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η
  sum_integral_le_fld : η.matrix_linear_le_lem_12 ≤ ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((A m μ : ℝ) - C m μ) * μ ∂zmodDef_38 p

structure ZmodStruct12 (n : ℕ) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : IsPrimeSumExistsPred8 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 (pS t lam e om n) (convexMeasureDef_518 t lam e om n) ε₁ δ
  b : IsPrimeSumExistsPred8 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 (convexMeasureDef_218 t lam e om) (convexMeasureDef_338 e om) ε₁ δ
  convex_measure_eq_lem_4730 : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : towerBound → ZMod (p ^ n), ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 s L L' →
    t * mvpolyPolyCoeffDef_50 p t lam e om n (coreArithmeticDef_1432 t lam e om n) (absDef_26 t lam e om n) - t * ε₁ ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs {linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s}
        (fun _ => t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L')) β.η
  prop_fld_1740 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → towerBound → ZMod (p ^ n), (∀ v ∈ N, ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 v (L v) (L' v)) →
    lam * (matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) (pS t lam e om n) +
        matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (convexMeasureDef_518 t lam e om n) - ε₁) ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
        (fun v => t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
          primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_290 t lam e om n) (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))) β.η
  prop_fld_118 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → towerBound → ZMod (p ^ n), (∀ v ∈ N, ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 v (L v) (L' v)) →
    lam * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om) +
        CoreArithmeticNs2462.mvpolyPolyDef_720 e * (mass_2 p n (convexMeasureDef_218 t lam e om) + mass_2 p n (convexMeasureDef_338 e om)) - ε₁) ≤
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p))
        (fun v => t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
          primeZmodDef_20 PolynomialRingsNs2078 n om (L' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)))) b.η

end AnalyticZeroFree
