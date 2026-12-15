module
public import Proofs.ArtinGalois.AbelianHeightsPrimeSpectrumIdeal

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module

private lemma sum_mem_lem_724 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma core_arithmetic_le_lem_5926 {n : ℝ} (hn : 0 ≤ n) (a : ℝ) {x y : EReal}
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

private lemma log_sum_eq_lem_30 {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    (m : AbelianHeightsNs168 K E g) (hm : m.Regular2) :
    ∑ s : K →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.IsCoeffNormSumEqPred s) =
      ((∑ s : K →+* ℂ, 1 / 2 * Real.log (m.IsCoeffNormSumEqPred s).toReal : ℝ) : EReal) := by
  rw [sum_mem_lem_724]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.log_pos_real (hm s).1.ne' (hm s).2.ne, ← EReal.coe_mul]

private lemma core_arithmetic_prop_lem_2630 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : AbelianHeightsNs168 K E g)
    (m' : AbelianHeightsNs168 L E' g) (hm : m.Regular2)
    (h_mem_hyp_368 : ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [h_mem_hyp_368]
  exact hm _

private lemma finrank_le_lem_114 {K L E E' : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E']
    (hsum : FinrankSumStruct6) (m : AbelianHeightsNs168 K E g) (m' : AbelianHeightsNs168 L E' g)
    (hm : m.Regular2)
    (h_mem_hyp_368 : ∀ s : L →+* ℂ, m'.IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (algebraMap K L)))
    (hF : m'.primeSpectrumSumDef ≤ ((finrank K L : ℝ) : EReal) * m.primeSpectrumSumDef) :
    ((finrank K L : ℝ) : EReal) * m.mvpolyPolyIdealDef_80 ≤ m'.mvpolyPolyIdealDef_80 := by
  have hm' := core_arithmetic_prop_lem_2630 m m' hm h_mem_hyp_368
  unfold AbelianHeightsNs168.mvpolyPolyIdealDef_80
  rw [log_sum_eq_lem_30 m hm, log_sum_eq_lem_30 m' hm']
  have hA : ∑ s : L →+* ℂ, 1 / 2 * Real.log (m'.IsCoeffNormSumEqPred s).toReal =
      (finrank K L : ℝ) * ∑ s : K →+* ℂ, 1 / 2 * Real.log (m.IsCoeffNormSumEqPred s).toReal := by
    simp_rw [h_mem_hyp_368]
    exact hsum K L fun t => 1 / 2 * Real.log (m.IsCoeffNormSumEqPred t).toReal
  rw [hA]
  exact core_arithmetic_le_lem_5926 (Nat.cast_nonneg _) _ hF

public theorem coeff_eq_lem_854 : IsArtinGaloisEqPred2242 := by
  intro h_step_hyp_7706 hsum hfin g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hE m hm
  obtain ⟨m', h_step_hyp_46074, hcoeff, h_mem_hyp_368⟩ := h_step_hyp_7706 g K L E E' φ hφ m
  have hm' := core_arithmetic_prop_lem_2630 m m' hm h_mem_hyp_368
  exact ⟨m', hm', finrank_le_lem_114 hsum m m' hm h_mem_hyp_368
    (hfin g K L E E' φ hφ hE m m' hm hm' h_step_hyp_46074 hcoeff)⟩

end Arithmetic2.AbelianHeights
