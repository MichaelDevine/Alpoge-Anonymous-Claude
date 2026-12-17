module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem aux_lem_18593 : complexDef_59 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.complex_eq_lem_59
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, aux_sym_10519, ModularForm.aux_sym_7873] using hc τ

end AuxNs3019
