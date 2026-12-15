module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

def coreArithmeticDef_1354 (t μ : ℝ) : ℝ := min 1 (max μ 0 / t)

def coreArithmeticDef_1146 (lam μ : ℝ) : ℝ := max μ 0 / lam

def coreArithmeticDef_1862 (t lam μ : ℝ) : ℝ := 2 * coreArithmeticDef_1354 t μ - 1 - 2 * coreArithmeticDef_1146 lam μ

def coreArithmeticDef_852 (H N' : ℕ) : towerBound → ℤ := fun o => core_arithmetic_iff_lem_206 (artinGaloisDef_50 H 0) o + (H : ℤ) * core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o

def coreArithmeticDef_2252 (N' : ℕ) : towerBound → ℤ := fun o => core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 2) o - core_arithmetic_iff_lem_206 (artinGaloisDef_50 N' 1) o

def coreArithmeticDef_1686 (H N' : ℕ) : Fin 2 → towerBound → ℤ := ![coreArithmeticDef_852 H N', coreArithmeticDef_2252 N']

end AnalyticZeroFree
