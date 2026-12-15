module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

def logSumDef_12 {A : MatrixLinearNs110} (ν : MatrixLinearNs110.ConvexMeasureNs A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) Chain2.o

def zmodDef_96 {A : MatrixLinearNs110} (ν : MatrixLinearNs110.ConvexMeasureNs A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def coreArithmeticDef_620 (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def coreArithmeticDef_1216 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, towerBound → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun j => t j • IsMvpolyPolyIdealEqZeroPred12 W (Z j)

end AnalyticZeroFree
