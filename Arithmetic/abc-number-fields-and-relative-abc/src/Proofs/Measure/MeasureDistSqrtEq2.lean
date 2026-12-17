import Proofs.Metric.DistSqrtNnreal
import Proofs.Measure.MeasureIntegrableFilterDefs
import Proofs.Measure.MeasurableMeasureIntegrableLe14
import Proofs.Measure.MeasurableMeasureIntegral15
import Proofs.Measure.MeasureTendstoEventually7

open MeasureTheory
open scoped NNReal

noncomputable section

namespace aux_sym_5167.E.AuxNs1675
open aux_sym_4249

private theorem aux_eq_lem_3617 {L : Type*} [aux_sym_7861 L] {y : aux_sym_6440 L} {d t : ℝ} (pos : 0 < t)
    (law : y.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = auxDef_3573 (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← aux_sym_6440.aux_eq_lem_3850, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      auxDef_3573]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open aux_sym_4249.AuxStruct315

theorem aux_lem_669 : aux_sym_2654 := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := aux_eq_lem_3617 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem aux_lem_24106 : auxDef_12420 := by
  intro hT hV L _ x w v e r b aux_sym_6589 hr law hd
  have aux_sym_4750 : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast aux_sym_6589)
  have aux_sym_1515 := hV L w v aux_sym_6589 law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have aux_sym_10411 : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, aux_sym_1515, aux_sym_1515, e1]
    have h := hT (Real.sqrt v) (a - r) a aux_sym_4750
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have aux_sym_9373 : ∀ (p q : aux_sym_6440 L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := aux_sym_6440.aux_le_lem_2020 p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (aux_le_lem_7259 _ (w.step (b - r)) _).trans (add_le_add (aux_sym_9373 x w b hd) (aux_sym_10411 b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := aux_le_lem_7259 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := aux_sym_9373 w x (b + r) (by rwa [dist_comm])
    have g2 := aux_sym_10411 (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [aux_eq_lem_3486, mul_div_assoc]
  linarith

end aux_sym_5167.E.AuxNs1675
