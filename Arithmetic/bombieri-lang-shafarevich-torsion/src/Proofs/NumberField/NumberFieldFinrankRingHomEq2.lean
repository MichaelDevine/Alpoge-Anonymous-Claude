module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

private lemma sum_eq_of_finset_lem_48 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma aux_eq_lem_12295 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
    (n : EReal) * -(x + (a : EReal)) = -((n : EReal) * x + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp
  induction x using EReal.rec with
  | bot =>
    rw [EReal.bot_add, EReal.neg_bot, EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.neg_bot,
      EReal.coe_mul_top_of_pos hn]
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn,
      EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.neg_top]
  | coe x =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    ring

variable {g : ℕ}

private lemma ring_hom_complex_of_number_field_lem {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AuxNs1953 K E g) (hm : m.AuxNs315) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal : ℝ) : EReal) := by
  rw [sum_eq_of_finset_lem_48]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem aux_lem_9542 : auxDef_1673 := by
  intro h_step_31185 h_step_347 h_step_13141 g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' h_step_40667 hcoeff h_step_4221
  have hfin : m'.ennrealSumDef_2 = ((finrank K L : ℝ) : EReal) * m.ennrealSumDef_2 :=
    h_step_347 K L m.intermediateFieldNumberFieldIdealDef m'.intermediateFieldNumberFieldIdealDef fun w w' hw =>
      h_step_31185 g K L E E' φ hφ hE m m' hm hm' h_step_40667 hcoeff w w' hw
  have h_step_31481 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.integralRingHomAlgHomDef s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal := by
    simp_rw [h_step_4221]
    exact h_step_13141 K L fun t => 1 / 2 * Real.log (m.integralRingHomAlgHomDef t).toReal
  unfold AuxNs1953.ringHomComplexLogDef
  rw [ring_hom_complex_of_number_field_lem m hm, ring_hom_complex_of_number_field_lem m' hm', h_step_31481, hfin,
    aux_eq_lem_12295 (Nat.cast_nonneg _)]

end aux_sym_5167.aux_sym_6953
