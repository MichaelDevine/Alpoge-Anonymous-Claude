import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.MvPolynomial.MvpolyMatrixLinearMap6

noncomputable section
open Filter Topology

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_11415 : continuousDef_27 := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, aux_sym_5185.aux_sym_10587 l g.fld_601.1, fun q => L (aux_sym_5185.aux_sym_2804 l q), L.continuous.comp_continuousOn ((aux_sym_5185.continuous_ne_zero_lem_2 l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have aux_sym_5420 : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.aux_sym_5420 (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := aux_sym_5185.aux_sym_7565 (pj := aux_sym_3763) (fun _ _ _ => rfl) l (C := aux_decl_194 (G t)) (p := fun y => P (y, t)) g.fld_601.1 g.fld_601.2.1 ne L
    (fun y q => (aux_sym_5420 y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => aux_sym_5185.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.aux_sym_1139 t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨aux_sym_10146 x, ((aux_sym_10046 _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.fld_601.2.1.mem_nhds r] with y s
  refine ⟨⟨aux_sym_5420 y s, aux_sym_5185.aux_sym_8220 l L (aux_sym_5420 y s) ?_⟩, (g.mem y s t m).1.1, aux_sym_10046 y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.fld_601.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end aux_sym_7646.aux_sym_8701
