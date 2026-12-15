import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126
import Proofs.PolynomialRings.PolynomialRingsNs1130NormIntegralEq

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_mem_lem_464 : IsContExistsPred24 := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, PolynomialRingsNs1130.val_lt_lem_294 l g.val_fld_1310.1, fun q => L (PolynomialRingsNs1130.norm_integral_eq_of_measurable_lem l q), L.continuous.comp_continuousOn ((PolynomialRingsNs1130.mvpoly_poly_cont_ne_zero_lem_2 l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have matrix_linear_eq_lem_6810 : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.matrix_linear_eq_lem_6810 (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := PolynomialRingsNs1130.artin_galois_eq_lem_7100 (pj := matrix_linear_iff_of_submodule_lem_24) (fun _ _ _ => rfl) l (C := cone_2 (G t)) (p := fun y => P (y, t)) g.val_fld_1310.1 g.val_fld_1310.2.1 ne L
    (fun y q => (matrix_linear_eq_lem_6810 y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => PolynomialRingsNs1130.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.combinatorics_graph_eq_lem_462 t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨matrix_linear_eq_lem_12938 x, ((combinatoricsGraphDef_634 _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.val_fld_1310.2.1.mem_nhds r] with y s
  refine ⟨⟨matrix_linear_eq_lem_6810 y s, PolynomialRingsNs1130.core_arithmetic_eq_lem_19028 l L (matrix_linear_eq_lem_6810 y s) ?_⟩, (g.mem y s t m).1.1, combinatoricsGraphDef_634 y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.val_fld_1310.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end ProjectiveVarieties.CoreArithmeticNs3214
