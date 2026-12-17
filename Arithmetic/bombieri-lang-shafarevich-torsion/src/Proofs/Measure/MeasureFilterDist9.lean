import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasureIntegralComplexLe6

open MeasureTheory Metric Filter Topology aux_sym_5167 aux_sym_5167.AuxNs5459

namespace aux_sym_7646
open MeasureIntegralNs17

theorem aux_lem_6189 : aux_decl_844 → complexTendstoNhdsDef_11 := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, aux_sym_8177, m, tb⟩ := z.aux_sym_456 n Z
  obtain ⟨-, s2, aux_sym_7098⟩ := z.aux_sym_4316 n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := aux_sym_7098.exists
  have gp : ∀ a, ∀ q ∈ Z.aux_sym_8060, 0 < Z.aux_sym_10411 a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have h_step_55982 := fun p (hp : p ∈ Z.aux_sym_8060) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.aux_sym_1723 (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have aux_sym_9724 := gp a' _ (m q hq).1
    obtain ⟨r, aux_sym_6612, B, hB⟩ := hb _ t s _ (mem_ball_self aux_sym_9724)
    exact aux_decl_367 (o.mem_nhds hq) aux_sym_8177.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self aux_sym_9724) e) aux_sym_9724 aux_sym_6612 (fun i => hh i _ t s)
      (fun i => ((z.aux_sym_1723 n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (complex_deriv_lem_205 s.2.1) fun ξ hξ => (h_step_55982 _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (h_step_55982 p hp).1
  simpa only [(h_step_55982 p hp).2, Fin.tail_cons] using this

end aux_sym_7646
