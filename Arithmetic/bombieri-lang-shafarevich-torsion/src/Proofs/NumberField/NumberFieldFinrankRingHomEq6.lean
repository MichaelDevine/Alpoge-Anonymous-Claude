module
public import Proofs.Galois.GaloisIntermediateFieldNumberField4

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module

private lemma sum_eq_of_finset_lem_55 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma aux_le_lem_9336 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
    (h : y ≤ (n : EReal) * x) :
    (n : EReal) * -(x + (a : EReal)) ≤ -(y + ((n * a : ℝ) : EReal)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [EReal.coe_zero, zero_mul] at h ⊢
    simpa using EReal.neg_le_neg_iff.2 h
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, le_bot_iff] at h
    rw [h, EReal.bot_add, EReal.neg_bot]
    exact le_top
  | top =>
    rw [EReal.top_add_coe, EReal.neg_top, EReal.coe_mul_bot_of_pos hn]
    exact bot_le
  | coe x =>
    induction y using EReal.rec with
    | bot => rw [EReal.bot_add, EReal.neg_bot]; exact le_top
    | top =>
      rw [← EReal.coe_mul] at h
      exact absurd h (not_le.2 (EReal.coe_lt_top _))
    | coe y =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg,
        EReal.coe_le_coe_iff]
      nlinarith

variable {g : ℕ}

private lemma ring_hom_complex_of_number_field_lem_2 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AuxNs1953 K E g) (hm : m.AuxNs315) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal : ℝ) : EReal) := by
  rw [sum_eq_of_finset_lem_55]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma of_ring_hom_alg_hom_lem_33 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AuxNs1953 K E g)
    (m' : AuxNs1953 L E' g) (hm : m.AuxNs315)
    (h_step_4221 : ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L))) :
    m'.AuxNs315 := fun s => by
  rw [h_step_4221]
  exact hm _

private lemma finrank_le_of_number_field_ring_hom_lem_4 {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : numberFieldFinrankRingHomDef_6) (m : AuxNs1953 K E g) (m' : AuxNs1953 L E' g)
    (hm : m.AuxNs315)
    (h_step_4221 : ∀ s : L →+* ℂ, m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp (algebraMap K L)))
    (hF : m'.ennrealSumDef_2 ≤ ((finrank K L : ℝ) : EReal) * m.ennrealSumDef_2) :
    ((finrank K L : ℝ) : EReal) * m.ringHomComplexLogDef ≤ m'.ringHomComplexLogDef := by
  have hm' := of_ring_hom_alg_hom_lem_33 m m' hm h_step_4221
  unfold AuxNs1953.ringHomComplexLogDef
  rw [ring_hom_complex_of_number_field_lem_2 m hm, ring_hom_complex_of_number_field_lem_2 m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.integralRingHomAlgHomDef s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal := by
    simp_rw [h_step_4221]
    exact hsum K L fun t => 1 / 2 * Real.log (m.integralRingHomAlgHomDef t).toReal
  rw [hA]
  exact aux_le_lem_9336 (Nat.cast_nonneg _) _ hF

public theorem aux_lem_28203 : auxDef_14180 := by
  intro h_step_6774 hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', h_step_40667, hcoeff, h_step_4221⟩ := h_step_6774 g K L E E' φ hφ m
  have hm' := of_ring_hom_alg_hom_lem_33 m m' hm h_step_4221
  exact ⟨m', hm', finrank_le_of_number_field_ring_hom_lem_4 hsum m m' hm h_step_4221
    (hfin g K L E E' φ hφ hE m m' hm hm' h_step_40667 hcoeff)⟩

end aux_sym_5167.aux_sym_6953
