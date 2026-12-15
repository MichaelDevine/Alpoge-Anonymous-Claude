module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart53
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

def zmodDef_324 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) : CurveReduction p M :=
  submoduleDef p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)

def sumZmodZmodDef_20 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ)

def zmodZmodDef_270 (N : Finset (OnePoint (ZMod p))) (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * zmodZmodDef_106 N fun v => d v m μ / μ.toNNReal

def sumZmodZmodDef_18 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) + sumZmodZmodDef_20 N (a - c) m μ) / 2

def primeSumZmodDef_8 (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => ((∑ v ∈ N, (a v m μ + c v m μ)) - sumZmodZmodDef_20 N (a - c) m μ) / 2

def primeZmodDef_24 (p n : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    ℝ :=
  (1 / 2) * ∑ m ∈ Finset.range n,
    ∫ μ in matrix_linear_eq_lem_80 p, ((zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p

def IsConvexMeasureLtPred24 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then artinGaloisDef_1432 U else if i = m then (1 - ε) • artinGaloisDef_1432 U else 0

def IsZmodLtPred2 (U : Set ℝ) (m : ℕ) (ε : ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i => if i < m then artinGaloisDef_1432 U else if i = m then ε • artinGaloisDef_1432 U else 0

variable {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def zmodDef_20 (S : WittSubspaceNs1120 D) (n : ℕ) (N : Finset (OnePoint (ZMod p))) (U : Set ℝ) (m : ℕ)
    (E₁ E₂ : towerBound → ZMod (p ^ n)) : CurveReduction p W.M :=
  (N.card : ℝ≥0)⁻¹ • zmodDef_324 N fun v => zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ v

end AnalyticZeroFree.Cone
