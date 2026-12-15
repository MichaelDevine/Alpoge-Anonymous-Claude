module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R}

theorem convex_measure_eq_lem_2758 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := convex_measure_eq_lem_58 h a ha
  rw [← h₁, ← h₂]
  exact CoreArithmeticNs170.Sub.core_arithmetic_prop_lem_2242 he

end ConvexMeasureNs826
end PlacedTensorLiouville
