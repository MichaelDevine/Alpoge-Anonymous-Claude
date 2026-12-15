module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

@[ext] structure FilteredRingGrading (L : Type*) [CoreArithmeticExtendNs4 L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_eq_fld : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_eq_fld_6 : IntegrableOn (fun a => a * (mass_2 L - val (step a))) (Set.Iio 0)

structure ConvexMeasureRingNs {L : Type*} [CoreArithmeticExtendNs4 L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  integrable_eq_fld : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  integrable_eq_fld_6 : IntegrableOn (fun a => a * (mass_2 L - val (step a))) (Set.Iio 0)

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]
@[reducible] def convexMeasureDef_16 (s : ℝ → L) (h : ConvexMeasureRingNs s) : FilteredRingGrading L :=
  ⟨s, h.anti, h.left, h.top, h.bot, h.integrable_eq_fld, h.integrable_eq_fld_6⟩
theorem convex_measure_eq_lem_4362 (x : FilteredRingGrading L) : ConvexMeasureRingNs x.step :=
  ⟨x.anti, x.left, x.top, x.bot, x.integrable_eq_fld, x.integrable_eq_fld_6⟩
def coeffAbsSumDef (x y : FilteredRingGrading L) (r : ℝ) : ℝ := ∫ a, ConvexMeasureNs2062.rel (x.step a) (y.step (a - r))
def integralDef_40 (x y : FilteredRingGrading L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (coeffAbsSumDef x y r + coeffAbsSumDef y x r))
end FilteredRingGrading

end PlacedTensorLiouville
