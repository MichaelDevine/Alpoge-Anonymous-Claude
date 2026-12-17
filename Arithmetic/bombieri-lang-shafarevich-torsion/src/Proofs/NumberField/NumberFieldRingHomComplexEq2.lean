module
public import Proofs.NumberField.NumberFieldMvpolyMatrix11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

private lemma sum_eq_of_finset_lem_154 {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_ne_lem {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hfin : (Function.support f).Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hi
    rw [hi, EReal.toENNReal_zero]]
  exact ENNReal.sum_ne_top.2 fun i _ => EReal.toENNReal_ne_top_iff.2 (htop i)

private lemma ennreal_sum_eq_lem {ι : Type*} (f : ι → EReal) (htop : ∀ i, f i ≠ ⊤)
    (hbot : ∀ i, f i ≠ ⊥) (hfin : (Function.support f).Finite) :
    ∃ r : ℝ, ((∑' i, (f i).toENNReal : ENNReal) : EReal) -
      ((∑' i, (-f i).toENNReal : ENNReal) : EReal) = (r : EReal) := by
  have ha := sum_ne_lem f htop hfin
  have hb := sum_ne_lem (fun i => -f i)
    (fun i h => hbot i (EReal.neg_eq_top_iff.1 h)) (hfin.subset fun i hi h0 => hi (by simp [h0]))
  refine ⟨(∑' i, (f i).toENNReal).toReal - (∑' i, (-f i).toENNReal).toReal, ?_⟩
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal ha, EReal.coe_ennreal_toReal hb]

theorem aux_lem_9097 : numberFieldDef_96 := by
  intro g L K _ _ _ _ m hreg hbot hc hfin
  obtain ⟨c, -, hcle⟩ := hc
  have htop : ∀ w, m.intermediateFieldNumberFieldIdealDef w ≠ ⊤ := fun w =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hcle w)
  obtain ⟨a, ha⟩ := ennreal_sum_eq_lem m.intermediateFieldNumberFieldIdealDef htop hbot hfin
  have h_step_4221 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      ((1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  refine ⟨-(a + ∑ s : L →+* ℂ, 1 / 2 * Real.log (m.integralRingHomAlgHomDef s).toReal), ?_⟩
  unfold AuxNs1953.ringHomComplexLogDef AuxNs1953.ennrealSumDef_2
  rw [ha, Finset.sum_congr rfl fun s _ => h_step_4221 s, ← sum_eq_of_finset_lem_154, ← EReal.coe_add,
    ← EReal.coe_neg]

end aux_sym_5167.aux_sym_6953
