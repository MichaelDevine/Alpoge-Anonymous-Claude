module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module

private lemma sum_mem_lem_616 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma core_arithmetic_eq_lem_19014 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) (x : EReal) :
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

private lemma log_sum_eq_lem_20 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AbelianHeightsNs168 K E g) (hm : m.Regular2) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.IsCoeffNormSumEqPred s).toReal : ℝ) : EReal) := by
  rw [sum_mem_lem_616]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

public theorem finrank_coeff_eq_lem : IsArtinGaloisEqPred226 := by
  intro h_le_hyp_8720 h_eq_hyp_44 h_step_hyp_14894 g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m m' hm hm' h_step_hyp_46074 hcoeff h_mem_hyp_368
  have hfin : m'.primeSpectrumSumDef = ((finrank K L : ℝ) : EReal) * m.primeSpectrumSumDef :=
    h_eq_hyp_44 K L m.PrimeSpectrumInjPrimeSpectrumStruct m'.PrimeSpectrumInjPrimeSpectrumStruct fun w w' hw =>
      h_le_hyp_8720 g K L E E' φ hφ hE m m' hm hm' h_step_hyp_46074 hcoeff w w' hw
  have h_sum_hyp_178 : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.IsCoeffNormSumEqPred s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.IsCoeffNormSumEqPred s).toReal := by
    simp_rw [h_mem_hyp_368]
    exact h_step_hyp_14894 K L fun t => 1 / 2 * Real.log (m.IsCoeffNormSumEqPred t).toReal
  unfold AbelianHeightsNs168.mvpolyPolyIdealDef_80
  rw [log_sum_eq_lem_20 m hm, log_sum_eq_lem_20 m' hm', h_sum_hyp_178, hfin,
    core_arithmetic_eq_lem_19014 (Nat.cast_nonneg _)]

end Arithmetic2.AbelianHeights
