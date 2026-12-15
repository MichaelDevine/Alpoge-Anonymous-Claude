import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_mem_lem_1088 : MatrixLinearStruct34 → IsDiffExistsPred2 → IsConvexMeasureEventuallyPred12 → IsConvexMeasureEventuallyPred2 := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, MatrixLinearNs80 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, schemesCurvesDef_228, h_step_hyp_61580, h_mem_hyp_836, Φ, norm_le_lem_972, mv⟩ := o.WittSubspaceNs1126 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.val_fld_1760 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ h_step_hyp_61580 schemesCurvesDef_228 h_mem_hyp_836 mv
  refine ⟨O, schemesCurvesDef_228, h_mem_hyp_836, Φ, μ', ⟨h_step_hyp_61580, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O schemesCurvesDef_228 Φ h_mem_hyp_836 norm_le_lem_972 fun x => mv x s schemesCurvesDef_228⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', h_step_hyp_42044, h_step_hyp_31800, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q h_mem_hyp_836 m _ xA
    have l := h1 A' c₀ c φ Q ⟨h_step_hyp_42044, sub.trans m.sub, m.val_fld_474, m.artin_galois_prop_lem_1672, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.val_fld_474, l.artin_galois_prop_lem_1672, l.smooth, l.holo, l.det, l.eq, l.metric, l.derivCoeffSumDef, ?_⟩, x0, h_step_hyp_31800⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t (h_mem_hyp_836 ht))).2.2 (G t) (P t) (hc.patch t (h_mem_hyp_836 ht))).1.1

end ProjectiveVarieties.CoreArithmeticNs3214
