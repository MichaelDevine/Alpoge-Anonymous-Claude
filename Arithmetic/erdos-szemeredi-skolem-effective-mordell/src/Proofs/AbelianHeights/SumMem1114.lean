module

public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField IsDedekindDomain

private lemma sum_mem_lem_1114 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_mem_lem_1188 {ι : Type*} (t : ι → ℝ) (S : Finset ι) (hS : ∀ i ∉ S, t i = 0) :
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

private lemma sum_eq_of_supp_lem_10 {ι : Type*} (t : ι → ℝ) (ht : (Function.support t).Finite) :
    ((∑' i, ((t i : EReal)).toENNReal : ENNReal) : EReal) -
        ((∑' i, (-(t i : EReal)).toENNReal : ENNReal) : EReal) = ((∑ᶠ i, t i : ℝ) : EReal) := by
  set S := ht.toFinset with h_step_hyp_43226
  have hS : ∀ i ∉ S, t i = 0 := fun i hi => by
    simpa [h_step_hyp_43226, Function.mem_support] using hi
  have hneg : ∀ i, -(t i : EReal) = ((-t i : ℝ) : EReal) := fun i => (EReal.coe_neg _).symm
  simp only [hneg]
  rw [sum_mem_lem_1188 t S hS, sum_mem_lem_1188 (fun i => -t i) S (fun i hi => by simp [hS i hi]),
    ← EReal.coe_sub, ← Finset.sum_sub_distrib, finsum_eq_sum_of_support_subset t (s := S)
      fun i hi => by_contra fun h => hi (hS i h)]
  simp only [max_zero_sub_eq_self]

public theorem prime_spectrum_eq_lem_24 : IsPrimeSpectrumLogSuppNePred := by
  intro g L K _ _ _ _ m hreg hfin zmodDef_48
  set t : HeightOneSpectrum (𝓞 L) → ℝ := fun w => (m.PrimeSpectrumInjPrimeSpectrumStruct w).toReal with h_step_hyp_45322
  have hF : ∀ w, m.PrimeSpectrumInjPrimeSpectrumStruct w = (t w : EReal) :=
    fun w => (EReal.coe_toReal (zmodDef_48 w).1 (zmodDef_48 w).2).symm
  have ht : (Function.support t).Finite :=
    hfin.subset fun w hw => by
      simp only [Function.mem_support, h_step_hyp_45322] at hw ⊢
      intro h
      exact hw (by rw [h, EReal.toReal_zero])
  have h_sum_hyp_158 : m.primeSpectrumSumDef = ((∑ᶠ w, t w : ℝ) : EReal) := by
    unfold AbelianHeightsNs168.primeSpectrumSumDef
    simp only [hF]
    exact sum_eq_of_supp_lem_10 t ht
  have h_mem_hyp_368 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) =
      (((1 / 2 : ℝ) * Real.log (m.IsCoeffNormSumEqPred s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold AbelianHeightsNs168.mvpolyPolyIdealDef_80
  rw [h_sum_hyp_158, Finset.sum_congr rfl fun s _ => h_mem_hyp_368 s, ← sum_mem_lem_1114, ← EReal.coe_add,
    ← EReal.coe_neg]

end Arithmetic2.AbelianHeights
