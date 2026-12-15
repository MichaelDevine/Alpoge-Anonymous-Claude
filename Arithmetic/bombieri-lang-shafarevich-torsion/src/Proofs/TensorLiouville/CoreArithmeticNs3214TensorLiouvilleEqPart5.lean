import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem tensor_liouville_eq_lem_700 : MatrixLinearStruct34 → IsContDetNormMemPred := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, polynomial_rings_le_lem_1078, -, core_arithmetic_le_lem_2942, core_arithmetic_le_lem_1704⟩ := o.ConvexMeasureNs1752 _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, val_fld_5732, -, -, val_fld_146⟩ := o.MatrixLinearNs1214 _ _ ((o.IsMvpolyPolyIdealExistsPred44 _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.ConvexMeasureNs2168 _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [mvpoly_poly_tot_deg_ne_zero_lem, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← core_arithmetic_le_lem_1704, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (val_fld_5732 _).2.1 (val_fld_146 _ polynomial_rings_le_lem_1078 core_arithmetic_le_lem_2942), ArtinGaloisNs80.IsSubmoduleIffPred, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end ProjectiveVarieties.CoreArithmeticNs3214
