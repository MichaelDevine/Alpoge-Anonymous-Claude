import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Topology.ComplexEventuallyFilterLe

noncomputable section
open Filter Topology Complex MeasureTheory
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_20489 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → auxDef_3803 := by
  intro l d1 d2 d3 n V _ _ _ G Z
  obtain ⟨c1, -, aux_sym_10146, aux_sym_10046, -⟩ := d1 n Z
  obtain ⟨-, t2, aux_sym_9222, aux_sym_8421, -⟩ := d3 n V G Z
  obtain ⟨g1, g2, -, -, aux_sym_1654, -⟩ := l.G2 n V G
  have sσ := aux_sym_8421 (fun x => G.σ (Z.g x)) (by simp)
  have gp := fun x => (l.aux_sym_4746 n).2.1 _ (Z.pos x)
  have aux_sym_6713 : ∀ x, (Z.g x).det ≠ 0 := fun x z => (gp x).1.ne' (by rw [z, zero_re])
  have aux_sym_816 : ∀ (u v : Z.M → V) (c : AuxStruct121 n Z.M) y, G.q (G.rep u c y) (G.rep v c y) = ((toP c y).det : ℝ) * G.q (u (c.symm y)) (v (c.symm y)) := fun u v c y => aux_sym_1654 _ _ _
  have aux_sym_10316 : ∀ c : AuxStruct121 n Z.M, detDef_3 c → ∀ y ∈ c.target, ContinuousAt (fun z => (toP c z).det * (Z.g (c.symm z)).det.re) y := fun c s y m => by
    obtain ⟨c', h, m', -⟩ := sσ (c.symm y)
    have a := (aux_sym_10046 c c' s (c1 c' h).1 _ ⟨c.map_target m, m'⟩).1
    rw [c.right_inv m] at a
    have b : ContinuousAt (auxDef_9352 Z.g c') (c' (c.symm y)) :=
      continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ((aux_sym_9222 c' h _ (c'.map_source m')).2.1 j k).continuousAt
    have aux_sym_8407 : ContinuousAt (fun z => (aux_sym_79 c c' z).det) y := ContinuousLinearMap.continuous_det.continuousAt.comp (a.continuousAt_fderiv (by simp))
    have aux_sym_6691 : ContinuousAt (fun z => (auxDef_9352 Z.g c' (c' (c.symm z))).det.re) y :=
      (continuous_re.comp continuous_id.matrix_det).continuousAt.comp (ContinuousAt.comp (f := c' ∘ c.symm) b a.continuousAt)
    refine (aux_sym_8407.mul aux_sym_6691).congr ?_
    filter_upwards [c.open_target.mem_nhds m, (c.continuousAt_symm m).eventually (c'.open_source.mem_nhds m')] with z aux_sym_7014 aux_sym_619
    have e := (aux_sym_10046 c c' s (c1 c' h).1 _ ⟨c.map_target aux_sym_7014, aux_sym_619⟩).2.2.1
    rw [c.right_inv aux_sym_7014] at e
    have e' : (toP c z).det = (toP c' (c' (c.symm z))).det * (aux_sym_79 c c' z).det := by
      rw [e]
      exact LinearMap.det_comp _ _
    show (aux_sym_79 c c' z).det * (pull _ _).det.re = _
    rw [(((l.aux_sym_4746 n).1 _ ((c1 c' h).2 _ (c'.map_source aux_sym_619)).1).2.2.2.2.2 _).2.2.1, c'.left_inv aux_sym_619, re_ofReal_mul, e']
    ring
  refine ⟨fun u v aux_sym_6786 aux_sym_8367 => ?_, fun c K s k sub => ?_⟩
  · have cF : Continuous fun x => G.q (u x) (v x) / (Z.g x).det := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨c, h, m, -⟩ := aux_sym_6786 x
      have s := (c1 c h).1
      have m' := c.map_source m
      have a : ContinuousAt (fun y => G.q (G.rep u c y) (G.rep v c y) / (((toP c y).det * (Z.g (c.symm y)).det.re : ℝ) : ℂ)) (c x) :=
        ((G.q.continuous.continuousAt.comp (((d2 n V G Z).2.2.1 u aux_sym_6786).2 c s _ m').1.continuousAt).clm_apply (((d2 n V G Z).2.2.1 v aux_sym_8367).2 c s _ m').1.continuousAt).div
          (continuous_ofReal.continuousAt.comp (aux_sym_10316 c s _ m')) (ofReal_ne_zero.2 (mul_pos (aux_sym_10146 c s _ m').2.2 (gp _).1).ne')
      refine (a.comp (c.continuousAt m)).congr ?_
      filter_upwards [c.open_source.mem_nhds m] with z aux_sym_7014
      rw [Function.comp_apply, aux_sym_816, c.left_inv aux_sym_7014, ofReal_mul, ← (gp z).2.1, mul_div_mul_left _ _ (ofReal_ne_zero.2 (aux_sym_10146 c s _ (c.map_source aux_sym_7014)).2.2.ne')]
    refine ⟨cF, fun μ hμ c s A a m => (hμ.2.2 c s _ cF A a m).trans (congrArg _ (funext fun y => ?_))⟩
    rw [aux_sym_816, mul_assoc, mul_div_cancel₀ _ (aux_sym_6713 _)]
  have e : ∀ y ∈ K, ∀ u : Z.M → V, (G.q (G.rep u c y) (G.complexDef_488 (fun x => G.σ (Z.g x)) c y (G.rep u c y))).re =
      (toP c y).det * (G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))).re := fun y m u => by
    rw [← ((t2 c s y (sub m)).1 _).2.1 u, aux_sym_816, re_ofReal_mul]
  obtain ⟨C, C0, h⟩ := aux_sym_8836.aux_sym_158 G.q k (S := G.complexDef_488 (fun x => G.σ (Z.g x)) c) (fun y m => (((t2 c s y (sub m)).1 _).1 sσ).continuousAt.continuousWithinAt)
    (fun y m => (aux_sym_10316 c s y (sub m)).continuousWithinAt) (fun y m => mul_pos (aux_sym_10146 c s y (sub m)).2.2 (gp _).1) fun y m r aux_sym_6612 => by
      have a : G.rep (fun _ : Z.M => G.Γ (auxDef_3953 c y) r) c y = r := by
        show (G.Γ (toP c y) * G.Γ (auxDef_3953 c y)) r = r
        rw [← g2, (aux_sym_10146 c s y (sub m)).2.1, g1]
        rfl
      have b := e y m fun _ => G.Γ (auxDef_3953 c y) r
      rw [a] at b
      rw [b]
      exact mul_pos (aux_sym_10146 c s y (sub m)).2.2 ((l.aux_sym_6404 n V G _ (Z.pos _)).2.2.1 _ fun z => aux_sym_6612 (a.symm.trans ((congrArg (G.Γ (toP c y)) z).trans (map_zero _))))
  refine ⟨C, C0, fun y m => ⟨fun u => ?_, (h y m).2⟩⟩
  have := (h y m).1 (G.rep u c y)
  rw [e y m, mul_div_mul_left _ _ (aux_sym_10146 c s y (sub m)).2.2.ne', ← div_ofReal_re, ← (gp _).2.1] at this
  exact this

end aux_sym_7646.aux_sym_8701
