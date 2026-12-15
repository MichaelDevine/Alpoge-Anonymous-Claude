module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R}

theorem convex_measure_eq_lem_2758 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') {a : ℝ} (ha : x.schemes_curves_eq_lem_2 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.convex_measure_prop_lem_14 ha
end ConvexMeasureNs826
end PlacedTensorLiouville
