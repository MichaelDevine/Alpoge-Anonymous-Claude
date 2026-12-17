import Proofs.Measure.MeasurableMeasureIntegral13
import Proofs.Measure.MeasureIntegralMatrix2

open MvPolynomial MeasureTheory Filter Topology

namespace aux_sym_7646.aux_sym_8701
open AuxNs6787

theorem aux_lem_1741 : AuxStruct109 → auxDef_5036 fun _ J _ _ _ D => aux_sym_995.aux_sym_127 J D.ϑ := fun o σ J J' _ _ D ok p U G G' P aux_sym_3836 ne => by
  obtain ⟨Q, β, A, h1, h2⟩ := o.AuxNs674 σ J J' p U G G' P aux_sym_3836 ne
  refine ⟨fun i => aux_sym_2220 p finProdFinEquiv ⁻¹' A i, fun i => Q i ∘ aux_sym_2220 p finProdFinEquiv, β,
    fun i => ⟨(aux_sym_2220 p finProdFinEquiv).continuous.measurable (h1 i).1, fun z hz => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, ⟨Ω, D, O, l, L, g, s, s'⟩, h⟩ := h1 i
    refine ⟨s (s' hz).2, (g.aux_sym_5420 _ (s' hz)).comp ((aux_sym_2220 p finProdFinEquiv).analyticAt z), (h _ hz).1, ?_, fun i' z' hz' t e e' => ?_⟩
    · filter_upwards [(aux_sym_2220 p finProdFinEquiv).continuous.continuousAt.preimage_mem_nhds ((g.fld_601.2.1.prod g.fld_601.2.2).mem_nhds (s' hz))] with q hq
      exact (g.mem _ hq.1 _ hq.2).1.1
    · exact ((h _ hz).2 i' _ hz' t e e').imp_right fun a => aux_injective_lem_341 _ a
  obtain ⟨pj, -, aux_sym_5862⟩ := ok (G' y) (o.aux_sym_9015 _ _ _ _ _ _ J' U G' aux_sym_3836.top y hy)
  obtain ⟨aux_sym_5862, -⟩ := aux_sym_5862 (G y) (P y) (aux_sym_3836.patch y hy)
  have aux_sym_8287 : ∀ i, MeasurableSet {w | (w, y) ∈ A i} := fun i => measurable_prodMk_right (h1 i).1
  rw [(o.AuxNs2307 σ J J' D ok p U G G' P aux_sym_3836 y hy).2]
  refine ((o.AuxNs6713 _ _ D.𝒢 _ (D.K (G' y)) _ aux_sym_5862.1).2 (fun i => {x | ∃ w ∈ {w | (w, y) ∈ A i}, D.ε (G' y) x = aux_sym_3763 (Q i (w, y))}) (fun i => {w | (w, y) ∈ A i})
    (fun i w => (P y).aux_sym_198 (RingHom.id ℂ) (β i) (Q i (w, y)) (aux_sym_7649 (fun w => Q i (w, y)) w)) (fun x => ?_) fun i => ⟨aux_sym_8287 i, fun ⟨x, w, hw, _⟩ => ?_⟩).trans
    (le_of_eq (tsum_congr fun i => ?_))
  · obtain ⟨z, hz, e⟩ : D.ε (G' y) x ∈ aux_sym_3763 '' aux_decl_194 (G' y) := pj.lines.2 ▸ Set.mem_range_self x
    obtain ⟨i, w, a, m, rfl⟩ := h2 y hy z hz
    exact ⟨i, w, m, e.symm.trans ((o.AuxNs3458 _ _ (G' y) _).2.2.1 a (left_ne_zero_of_smul hz.1))⟩
  · obtain ⟨-, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    obtain ⟨c, c1, c2, aux_sym_10146⟩ := aux_sym_7565 o.aux_sym_5185 g pj (B := {w | (w, y) ∈ A i}) (fun w hw => s' hw) ⟨w, hw⟩
    refine ⟨c, c1, c2, fun x hx => ?_⟩
    have hx := c2.le hx
    have t := aux_sym_5862.2 c (fun w => Q i (w, y)) x (β i) c1 (aux_sym_10146 x hx.1) (h (c x, y) hx.2).1
    exact t
  · obtain ⟨m, ⟨Ω, D', O, l, L, g, s, s'⟩, h⟩ := h1 i
    rw [integral_complex_eq_of_ennreal_lem finProdFinEquiv]
    refine setLIntegral_congr_fun (measurable_prodMk_left ((aux_sym_2220 p finProdFinEquiv).continuous.measurable m)) fun z hz => ?_
    have e := funext (complex_deriv_eq_lem_28 finProdFinEquiv (Q i) y z (g.aux_sym_5420 _ (s' hz)).differentiableAt)
    exact congrArg (fun w => ‖(P y).aux_sym_198 (RingHom.id ℂ) (β i) (Q i (z ∘ finProdFinEquiv.symm, y)) w‖ₑ ^ 2) e.symm

end aux_sym_7646.aux_sym_8701
