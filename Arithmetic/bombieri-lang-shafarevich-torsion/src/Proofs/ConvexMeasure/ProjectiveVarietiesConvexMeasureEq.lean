import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.ConvexMeasure.ConvexMeasureNs928CoreArithmeticLt

open MeasureTheory Metric Filter Topology Arithmetic2 Arithmetic2.Hyperbolic

namespace ProjectiveVarieties
open ConvexMeasureNs928

theorem convex_measure_eq_lem_1494 : IsAbelianHeightsExistsPred226 → IsTendstoNormExistsPred2 := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, IsConvexMeasureLePred102, m, tb⟩ := z.combinatorics_graph_exists_lem_10 n Z
  obtain ⟨-, s2, witt_subspace_eq_lem_2272⟩ := z.IsMvpolyPolyAbsEventuallyPred n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := witt_subspace_eq_lem_2272.exists
  have gp : ∀ a, ∀ q ∈ Z.matrix_linear_nonempty_lem_12, 0 < Z.abelian_heights_eq_lem_3072 a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have h_step_hyp_63204 := fun p (hp : p ∈ Z.matrix_linear_nonempty_lem_12) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.val_fld_860 (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have IsCoreArithmeticExistsPred468 := gp a' _ (m q hq).1
    obtain ⟨r, abelianHeightsDef_526, B, hB⟩ := hb _ t s _ (mem_ball_self IsCoreArithmeticExistsPred468)
    exact core_arithmetic_eq_lem_236 (o.mem_nhds hq) IsConvexMeasureLePred102.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self IsCoreArithmeticExistsPred468) e) IsCoreArithmeticExistsPred468 abelianHeightsDef_526 (fun i => hh i _ t s)
      (fun i => ((z.val_fld_860 n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (diff_on_diff_cont_eventually_lem s.2.1) fun ξ hξ => (h_step_hyp_63204 _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (h_step_hyp_63204 p hp).1
  simpa only [(h_step_hyp_63204 p hp).2, Fin.tail_cons] using this

end ProjectiveVarieties
