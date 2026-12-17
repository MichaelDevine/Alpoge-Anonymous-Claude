import Proofs.Measure.MeasurableMeasureIntegral13
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_22167 : AuxStruct47 → traceEventuallyNhdsDef → matrixLinearMapComplexDef := by
  intro o mv σ J J' _ _ D hD p U G G' P hc s hs
  have h := fun t ht => hD (G' t) (o.aux_sym_9015 _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, AuxNs244 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨O, aux_sym_2887, h_step_10270, Φ, μ', mt, aux_sym_10413, -⟩ := mv σ J J' D hD p U G G' P hc s hs
  obtain ⟨rk, hig⟩ := o.AuxNs713 _ _ D.𝒢 (D.Z (G' s)) (D.K (G' s)) (E p) O (fun t => D.Z (G' t)) (fun t => D.K (G' t)) Φ μ' _ mt
  generalize (D.K (G' s)).aux_sym_332 = r at rk
  classical
  choose β' ι ι' hβ' using fun t (ht : t ∈ O) => (h t (h_step_10270 ht)).2.1 r (rk t ht).1
  obtain ⟨β, e0⟩ : ∃ β : ∀ t, Fin r → Completion (D.K (G' t)).S, ∀ t ht, β' t ht = β t :=
    ⟨fun t => if ht : t ∈ O then β' t ht else 0, fun t ht => (dif_pos ht).symm⟩
  simp only [e0] at hβ'
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ' t ht).1
  refine ⟨r, O, θ', fun t => co (β t) ((D.K (G' t)).top (D.Ω (G' t) (P t))), aux_sym_2887, ⟨hi.isOpen, hi.comm, hi.nil, hi.aux_sym_8744,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨C, A, Y, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := hi.frame t ht
    exact ⟨C, A, Y, a1, a2, a3, aux_sym_6438, aux_sym_6135, fun x m => aux_sym_1912 x ⟨_, rfl, m⟩⟩
  obtain ⟨fr, h1, h2⟩ := hβ' t ht
  choose μ hμ using fun v => (o.aux_sym_9640.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj t (h_step_10270 ht) v).1
  have key : ∀ v, θ' t v = auxDef_10385 (β t) ((D.K (G' t)).aux_sym_1211 (μ v)) := fun v => (e t ht v).trans
    ((o.aux_sym_1772 _ _ D.𝒢 _ (D.K (G' t)) r (β t) fr _ (μ v) ((rk t ht).2 v)
      ((o.aux_sym_9640.1 _ _ _ J' _ _ _ _ (pj t (h_step_10270 ht))).2.2 _ (hμ v)).1).2.1 (aux_sym_10413 t ht v _ (hμ v)))
  refine ⟨(rk t ht).1, fun v => ?_, ι' t ht, fun j v => (h2 (P t) j _ (fun i => μ (v i)) fun i => hμ (v i)).trans ?_⟩
  · rw [aux_sym_5344, h1 _ _ (hμ v), ← key, norm_smul, LinearIsometry.norm_map, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases r with _ | r
    · rw [Subsingleton.elim (θ' t v) 0, map_zero, norm_zero, mul_zero, mul_zero]
    · rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [funext fun i => key (v i), AuxNs400.aux_sym_205, List.map_ofFn]
    rfl

end aux_sym_7646.aux_sym_8701
