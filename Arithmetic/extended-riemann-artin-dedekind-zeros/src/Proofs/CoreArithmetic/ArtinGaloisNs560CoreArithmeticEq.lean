module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370

variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : Set X}

theorem core_arithmetic_eq_lem_20514 (h : CoreArithmeticNs488 K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u none ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, convex_measure_eq_lem_5106 h hn (fun i _ => hu i),
    CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem core_arithmetic_eq_lem_22348 (h : CoreArithmeticNs488 K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u = u none ⊞₂ u (some none) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun z => u (some (some z)) := by
  rw [core_arithmetic_eq_lem_20514 h u hu, core_arithmetic_eq_lem_20514 h (fun a => u (some a)) (fun a => hu _),
    CoreArithmeticNs488.convex_measure_eq_lem_18 h (hu _) (hu _) (AnalyticZeroFree.core_arithmetic_mem_lem_690 h _ fun i _ => hu _)]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs560

end
