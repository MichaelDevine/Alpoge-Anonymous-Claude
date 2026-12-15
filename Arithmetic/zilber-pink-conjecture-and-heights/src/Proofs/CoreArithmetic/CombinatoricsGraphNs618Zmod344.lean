module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)

def zmodDef_344 (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → towerBound → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.ideal_mem_of_mvpoly_poly_lem S n b fun ω α => zmodZmodDef_24 E i j (s : ZMod (p ^ n)) α ω

def IsPrimeExistsPred20 (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def coreArithmeticDef_1238 (MatrixLinearNs540 T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * MatrixLinearNs540 ^ 2 * T ^ 4 * (1 + k ^ 2 * coreArithmeticDef_620 (8 * card * τ) (3 * T ^ 2))

end AnalyticZeroFree
