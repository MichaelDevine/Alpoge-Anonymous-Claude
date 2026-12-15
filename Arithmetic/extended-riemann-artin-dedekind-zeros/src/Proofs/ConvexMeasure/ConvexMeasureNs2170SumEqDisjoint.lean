module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem sum_eq_of_disjoint_lem_2 {σ : Type} [Fintype σ] {J : σ → Finset CombinatoricsGraphNs16}
    (matrix_eq_zero_lem_168 : Pairwise fun i j => Disjoint (J i) (J j)) {x x' : σ → w.A.M.F}
    (hx : ∀ i, ConvexMeasureConeNs26 (J i) (x i) ∧ (x i).integrable_integral_eq_of_tendsto_lem = 0) (hx' : ∀ i, ConvexMeasureConeNs26 (J i) (x' i) ∧ (x' i).integrable_integral_eq_of_tendsto_lem = 0) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ x) (core_arithmetic_prop_lem_1546 Finset.univ x') ^ 2 = ∑ i, dist (x i) (x' i) ^ 2 := by
  classical
  have h := AnalyticZeroFree.disjoint_eq_lem_30 J x x' (fun i => (hx i).1) (fun i => (hx' i).1) (fun i => (hx i).2)
    (fun i => (hx' i).2) Finset.univ.toList
    ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ c _ hac => matrix_eq_zero_lem_168 hac)
  rw [← Finset.sum_map_toList]
  exact h

end ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170
