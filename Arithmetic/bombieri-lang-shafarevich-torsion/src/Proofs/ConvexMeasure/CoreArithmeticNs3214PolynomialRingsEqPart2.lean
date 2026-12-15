import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.ConvexMeasure.PolynomialRingsNs1000Nu2

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem polynomial_rings_eq_lem_1146 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred86 → IsConvexMeasureExistsPred12 := by
  intro L ch IsMatrixLinearExistsPred212 n Z
  obtain ⟨m, ⟨G⟩⟩ := L.CoreArithmeticNs3954 n
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := ch n Z
  have := PolynomialRingsNs1000.convex_measure_eq_lem_36 n
  have g := fun x => (L.MatrixLinearNs1222 n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := PolynomialRingsNs1000.convex_measure_eq_lem_7024 volume (IsDetLtPred (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (matrix_linear_eq_lem_12938 c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.artin_galois_prop_lem_1672 x)).1, mem_chart_source _ x, by
      refine (PolynomialRingsNs1000.cont_det_eq_of_matrix_lem fun j k => (((IsMatrixLinearExistsPred212 n _ G Z).2.2.1 _ (Z.artin_galois_prop_lem_1672 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [convexMeasureDef_610, (((L.MatrixLinearNs1222 n).1 _ ((c1 _ (Z.artin_galois_prop_lem_1672 x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := combinatoricsGraphDef_634 c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(mvpoly_poly_eq_lem_4 c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, PolynomialRingsNs1000.cont_matrix_det_eq_lem, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end ProjectiveVarieties.CoreArithmeticNs3214
