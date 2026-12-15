module

public import Proofs.ConvexMeasure.WittSubspaceNs122FConvexMeasureNs1340

public import Proofs.ConvexMeasure.MatrixLinearNs370SumZmodExistsPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (absZmodDef_26)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

def zmodDef_30 (W : primeZmodDef_40 p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → towerBound → ZMod (p ^ n)) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α => matrixDerivDef_4 W n (E α)

def matrix_linear_prop_of_mvpoly_poly_lem_16 {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → towerBound → R) : towerBound → R :=
  fun ω => ∑ α, a α * E α ω

def zmodZmodDef_18 {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → towerBound → ZMod (p ^ n)) : towerBound → ZMod p :=
  matrix_linear_prop_of_mvpoly_poly_lem_16 (fun α => zmodZmodDef_58 p 0 (a α)) fun α => zmodZmodDef_58 p i ∘ E α

def convexMeasureDef_462 {n : ℕ} (q y : ConvexMeasureNs1340 W n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (absZmodDef_14 E₁ E₂ s) ⊞₂ y (absZmodDef_26 E₁ E₂ s)

def zmodZmodDef_196 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) (E₁ E₂ : towerBound → ZMod (p ^ (j + 1))) : W.M.F :=
  (convexMeasureDef_670 D η l j).up (j + 1) E₁ ⊞₂ (convexMeasureDef_670 D η l j).up (j + 1) E₂

def zmodDef_230 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : towerBound → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 (γ * (1 - convexMeasureDef_566 η l)) (absZmodDef_14 (zmodZmodDef_58 p 0 ∘ E₁) (zmodZmodDef_58 p 0 ∘ E₂) v)) s ⊞₂
    zmodDef_6 p C (fun v => D.zmod_eq_of_measurable_lem_2 (γ * convexMeasureDef_566 η l) (absZmodDef_14 (zmodZmodDef_58 p j ∘ E₁) (zmodZmodDef_58 p j ∘ E₂) v)) s

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
