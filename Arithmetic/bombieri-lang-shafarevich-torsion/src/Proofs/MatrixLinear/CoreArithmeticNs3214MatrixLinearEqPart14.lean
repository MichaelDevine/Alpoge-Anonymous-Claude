import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs3264CoreArithmeticEq

noncomputable section
open Filter Topology Complex MeasureTheory
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem matrix_linear_eq_lem_8728 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 → IsConvexMeasureExistsPred86 → IsSumIffPred8 := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := d1 n Z
  obtain ⟨-, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, artin_galois_eq_lem_1364, -⟩ := l.G2 n V G
  have sσ := matrix_linear_lt_lem_352 (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.MatrixLinearNs1222 n).2.1 _ (Z.pos x)
  have matrixLinearDef_936 : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have coreArithmeticDef_224 : ∀ (u v : Z.M → V) (c : ComplexAnalyticNs64 n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => artin_galois_eq_lem_1364 _ _ _
  have cont_deriv_norm_eq_lem_4 : ∀ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (combinatoricsGraphDef_634 c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (convexMeasureDef_610 Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((matrix_linear_le_lem_2088 c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have mvpoly_poly_eq_lem_1986 : ContinuousAt (fun z => (mvpoly_poly_eq_lem_4 c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have polynomial_rings_eq_lem_4406 : ContinuousAt (fun z => (convexMeasureDef_610 Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (mvpoly_poly_eq_lem_1986.mul polynomial_rings_eq_lem_4406).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    have e := (combinatoricsGraphDef_634 c c' s (c1 c' h).1 _ ⟨c.map_target matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩).2.2.1
    rw [c.right_inv matrix_linear_mem_lem_1776] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (mvpoly_poly_eq_lem_4 c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (mvpoly_poly_eq_lem_4 c c' z).det * (pull _ _).det.re = _
    rw [(((l.MatrixLinearNs1222 n).1 _ ((c1 c' h).2 _ (c'.map_source matrix_linear_ne_zero_lem_38)).1).2.2.2.2.2 _).2.2.1, c'.left_inv matrix_linear_ne_zero_lem_38, re_ofReal_mul, e']
    ring
  refine ⟨fun u v mvpoly_poly_ideal_mem_lem_34 schemesCurvesDef_666 => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := mvpoly_poly_ideal_mem_lem_34 x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u mvpoly_poly_ideal_mem_lem_34).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v schemesCurvesDef_666).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (cont_deriv_norm_eq_lem_4 c s _ m')) (ofReal_ne_zero.2 (mul_pos (matrix_linear_eq_lem_12938 c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z matrix_linear_mem_lem_1776
      rw [Function.comp_apply, coreArithmeticDef_224, c.left_inv matrix_linear_mem_lem_1776, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (matrix_linear_eq_lem_12938 c s _ (c.map_source matrix_linear_mem_lem_1776)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [coreArithmeticDef_224, mul_assoc, mul_div_cancel₀ _ (matrixLinearDef_936 _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.convexMeasureDef_672 (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, coreArithmeticDef_224, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := CoreArithmeticNs3264.val_mem_lem G.q k (S := G.convexMeasureDef_672 (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (cont_deriv_norm_eq_lem_4 c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (matrix_linear_eq_lem_12938 c s y (sub m)).2.2 (gp _).1) fun y m r abelianHeightsDef_526 => by
      have a : G.rep (fun _ : Z.M => G.Γ (convexMeasureDef_260 c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (convexMeasureDef_260 c y)) r = r
        rw [← g2, (matrix_linear_eq_lem_12938 c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (convexMeasureDef_260 c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (matrix_linear_eq_lem_12938 c s y (sub m)).2.2 ((l.CoreArithmeticNs2394 n V G _ (Z.pos _)).2.2.1 _ fun z => abelianHeightsDef_526 (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (matrix_linear_eq_lem_12938 c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end ProjectiveVarieties.CoreArithmeticNs3214
