import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Measure.MeasurableMeasureIntegral6

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_5518 : AuxStruct51 → auxDef_5440 → complexContinuousDef_5 → auxDef_970 := by
  intro L ch aux_sym_4070 n Z
  obtain ⟨m, ⟨G⟩⟩ := L.aux_sym_10825 n
  obtain ⟨c1, -, aux_sym_10146, aux_sym_10046, -⟩ := ch n Z
  have := aux_sym_4567.measure_lem n
  have g := fun x => (L.aux_sym_4746 n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := aux_sym_4567.aux_sym_10069 volume (detDef_3 (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (aux_sym_10146 c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.aux_sym_5811 x)).1, mem_chart_source _ x, by
      refine (aux_sym_4567.det_continuous_of_matrix_lem fun j k => (((aux_sym_4070 n _ G Z).2.2.1 _ (Z.aux_sym_5811 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [auxDef_9352, (((L.aux_sym_4746 n).1 _ ((c1 _ (Z.aux_sym_5811 x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := aux_sym_10046 c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(aux_sym_79 c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, aux_sym_4567.det_eq_lem_3, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end aux_sym_7646.aux_sym_8701
