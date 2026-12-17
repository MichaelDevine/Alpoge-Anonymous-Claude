import Proofs.Measure.MeasurableMeasureIntegral13
set_option autoImplicit false

noncomputable section
open Filter Topology
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_27187 : AuxStruct47 → complexDerivDef_16 → traceEventuallyNhdsDef_2 → traceEventuallyNhdsDef := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, AuxNs244 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, aux_sym_2887, h_step_54488, h_step_10270, Φ, aux_sym_8801, mv⟩ := o.aux_sym_10151 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.fld_773 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ h_step_54488 aux_sym_2887 h_step_10270 mv
  refine ⟨O, aux_sym_2887, h_step_10270, Φ, μ', ⟨h_step_54488, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O aux_sym_2887 Φ h_step_10270 aux_sym_8801 fun x => mv x s aux_sym_2887⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', h_step_37086, h_step_28046, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q h_step_10270 m _ xA
    have l := h1 A' c₀ c φ Q ⟨h_step_37086, sub.trans m.sub, m.fld_224, m.aux_sym_5811, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.fld_224, l.aux_sym_5811, l.smooth, l.holo, l.det, l.eq, l.metric, l.aux_sym_2737, ?_⟩, x0, h_step_28046⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t (h_step_10270 ht))).2.2 (G t) (P t) (hc.patch t (h_step_10270 ht))).1.1

end aux_sym_7646.aux_sym_8701
