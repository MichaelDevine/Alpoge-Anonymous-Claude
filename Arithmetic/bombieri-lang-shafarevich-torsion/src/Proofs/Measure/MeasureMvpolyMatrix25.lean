import Proofs.Measure.MeasurableMeasureIntegral13
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_23740 : AuxStruct47 → integralDetContinuousDef := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, aux_sym_6212, -, aux_sym_4882, aux_sym_2799⟩ := o.AuxNs5476 _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, aux_sym_9427, -, -, aux_sym_629⟩ := o.AuxNs3085 _ _ ((o.aux_sym_3143 _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.AuxNs6713 _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [aux_sym_333, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← aux_sym_2799, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (aux_sym_9427 _).2.1 (aux_sym_629 _ aux_sym_6212 aux_sym_4882), AuxNs400.aux_sym_205, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end aux_sym_7646.aux_sym_8701
