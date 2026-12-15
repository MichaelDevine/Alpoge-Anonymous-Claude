module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.MatrixLinearNs370Zmod30Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

def IsPrimeZmodLtPred4 (j : ℕ) (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def ideal_mem_of_mvpoly_poly_lem {σ : Type} [Fintype σ] (S : WittSubspaceNs1120 D) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : towerBound → σ → ZMod (p ^ n)) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => primeZmodDef_20 S n (a α) fun ω => E ω α

def matrixMatrixDef_4 (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i))

def mass_2 (p n : ℕ) [Fact p.Prime] (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i))

def finrankSubmoduleLogDef (p n : ℕ) [Fact p.Prime] (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ i ∈ Finset.range n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i))

def zmodDef_164 (S : WittSubspaceNs1120 D) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  convexMeasureDef_462 (primeZmodDef_20 S n a) (primeZmodDef_20 S n c) E₁ E₂ v

end AnalyticZeroFree.Cone
