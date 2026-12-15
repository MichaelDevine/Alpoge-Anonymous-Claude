module
public import Proofs.ConvexMeasure.ConvexMeasureNs188PrimeZmod50

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

def zmodZmodDef_142 {r n : ℕ} (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (j : ℕ) : towerBound → Fin (r + 1) → ZMod p :=
  fun ω α => zmodZmodDef_58 p j (Z ω α)

def absZmodDef_30 (r : ℕ) (ω c : ℝ → ℝ≥0) (i : Fin (r + 1)) : ℝ → ℝ≥0 := (r - (i : ℕ)) • ω + c

def absZmodZmodDef (D : ConvexMeasureNs90 W) {r : ℕ} (γ : Fin (r + 1) → ℝ → ℝ≥0) (e : towerBound → Fin (r + 1) → ZMod p) : Node2 → W.M.F
  | none => core_arithmetic_prop_lem_1546 Finset.univ fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (γ (Fin.rev i))) fun ω => e ω i
  | some u => core_arithmetic_prop_lem_1546 Finset.univ fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (γ i)) fun ω => sumDef_528 (u : ZMod p) (e ω) i

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
