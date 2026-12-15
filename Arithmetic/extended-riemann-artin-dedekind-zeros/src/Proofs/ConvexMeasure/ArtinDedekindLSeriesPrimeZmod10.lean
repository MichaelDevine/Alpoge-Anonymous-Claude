module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def _root_.AnalyticZeroFree.CombinatoricsGraphNs232.primeZmodDef_10 (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q CoreArithmeticNs3504 : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1)) : w.A.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end ArtinDedekindLSeries
