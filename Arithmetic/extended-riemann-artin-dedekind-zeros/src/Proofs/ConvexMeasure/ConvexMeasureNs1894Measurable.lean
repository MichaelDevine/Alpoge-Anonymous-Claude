module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ConvexMeasureNs1488

variable {r n : ℕ}

def measurableDef (I : Set ℝ) (t : AbsAbsStruct r) : AbsAbsStruct r := fun i j => I.indicator (t i j)

theorem convex_measure_prop_of_measurable_lem_96 {I : Set ℝ} (hI : MeasurableSet I) {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) :
    IsConvexMeasureEqPred56 n (measurableDef I t) := by
  intro i
  obtain ⟨hm, ⟨AbelianHeightsNs314, h_step_hyp_16512⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨AbelianHeightsNs314, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => h_step_hyp_16512 m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem measurable_eq_lem_12 (a : ℝ) : MeasurableSet (IsAbsLePred30 a) :=
  measurableSet_le measurable_const measurable_id

theorem measurable_eq_lem_116 {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (IsPrimePrimeLtPred6 a B e) :=
  (hB.diff (measurable_eq_lem_12 a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem measurable_prop_lem_10 {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (convexMeasureDef_88 a lo B) :=
  ((measurable_eq_lem_12 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_eq_lem_116 hB e)).compl

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1894
