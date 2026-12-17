module

public import Proofs.Measure.MeasureIntermediateFieldNumberField3

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain

private lemma sum_eq_of_finset_lem_93 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ennreal_sum_eq_of_finset_lem {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ i ∈ S, max (t i) 0 : ℝ) : EReal) := by
  have h₁ : ∀ i, ((t i : EReal)).toENNReal = ENNReal.ofReal (max (t i) 0) := fun i => by
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rcases le_total (t i) 0 with h | h
    · simp [h, ENNReal.ofReal_of_nonpos]
    · simp [h]
  simp only [h₁]
  rw [tsum_eq_sum (s := S) (fun i hi => by simp [hS i hi]),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _), EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun i _ => le_max_right _ _)]

private lemma ennreal_sum_eq_lem_2 {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with h_step_38171
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [h_step_38171, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [ennreal_sum_eq_of_finset_lem t S hS, ennreal_sum_eq_of_finset_lem (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem aux_lem_32044 : numberFieldRingHomComplexDef_2 := by
  intro g L K _ _ _ _ m hreg hfin aux_sym_1515
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.intermediateFieldNumberFieldIdealDef w).toReal with h_step_40009
  have hF : ∀ w, m.intermediateFieldNumberFieldIdealDef w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (aux_sym_1515 w).1 (aux_sym_1515 w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, h_step_40009] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have h_step_27898 : m.ennrealSumDef_2 = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold AuxNs1953.ennrealSumDef_2
    simp only [hF]
    exact ennreal_sum_eq_lem_2 t ht
  have h_step_4221 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.integralRingHomAlgHomDef s) =
      (((1 / 2 : ℝ) * Real.log (m.integralRingHomAlgHomDef s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold AuxNs1953.ringHomComplexLogDef
  rw [h_step_27898, Finset.sum_congr rfl fun s _ => h_step_4221 s, ← sum_eq_of_finset_lem_93, ← EReal.coe_add,
    ← EReal.coe_neg]

end aux_sym_5167.aux_sym_6953
