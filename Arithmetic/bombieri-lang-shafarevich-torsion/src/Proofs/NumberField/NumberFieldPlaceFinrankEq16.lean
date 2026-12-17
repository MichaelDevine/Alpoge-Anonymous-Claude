module
public import Proofs.Galois.GaloisIntermediateFieldNumberField4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module
open scoped ENNReal

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private def idealDef_91 (w : HeightOneSpectrum (𝓞 K)) :
    {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w} ≃
      w.asIdeal.primesOver (𝓞 L) where
  toFun w' := ⟨w'.1.asIdeal, w'.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w'.2).symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver w.ne_bot Q.2⟩,
    HeightOneSpectrum.ext Q.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (K) in
private def auxDef_3661 (w' : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K)

private lemma finrank_sum_eq_lem_3 (w : HeightOneSpectrum (𝓞 K))
    [Fintype {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w}] :
    ∑ w' : {w' : HeightOneSpectrum (𝓞 L) // HeightOneSpectrum.under (𝓞 K) w' = w},
      auxDef_3661 K w'.1 = finrank K L := by
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank w.asIdeal (𝓞 L)]
  exact Fintype.sum_equiv (idealDef_91 w) _ _ (fun _ => rfl)

private lemma finrank_ennreal_lem (h : HeightOneSpectrum (𝓞 K) → ℝ≥0∞) :
    ∑' w' : HeightOneSpectrum (𝓞 L),
        (auxDef_3661 K w' : ℝ≥0∞) * h (HeightOneSpectrum.under (𝓞 K) w') =
      (finrank K L : ℝ≥0∞) * ∑' w, h w := by
  let π : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 K) := HeightOneSpectrum.under (𝓞 K)
  rw [← (Equiv.sigmaFiberEquiv π).tsum_eq, ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  let : Fintype {w' // π w' = w} := Fintype.ofEquiv _ (idealDef_91 w).symm
  rw [tsum_fintype, ← finrank_sum_eq_lem_3 (L := L) w, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [show HeightOneSpectrum.under (𝓞 K) w'.1 = w from w'.2]

private lemma ennreal_nnreal_eq_lem_16 (n : ℕ) : ((n : ℝ≥0∞) : EReal) = ((n : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_natCast, EReal.coe_ennreal_ofReal, max_eq_left (Nat.cast_nonneg _)]

theorem aux_lem_19383 : numberFieldPlaceFinrankDef_7 := by
  intro K L _ _ _ _ _ f f' hf'
  have hmul : ∀ (w' : HeightOneSpectrum (𝓞 L)) (x : EReal),
      (((auxDef_3661 K w' : ℝ) : EReal) * x).toENNReal =
        (auxDef_3661 K w' : ℝ≥0∞) * x.toENNReal := fun w' x => by
    rw [EReal.toENNReal_mul (EReal.coe_nonneg.2 (Nat.cast_nonneg _)), ← ennreal_nnreal_eq_lem_16,
      EReal.toENNReal_coe]
  have hpos : ∀ w' : HeightOneSpectrum (𝓞 L), (f' w').toENNReal =
      (auxDef_3661 K w' : ℝ≥0∞) * (f (HeightOneSpectrum.under (𝓞 K) w')).toENNReal := fun w' => by
    rw [hf' (HeightOneSpectrum.under (𝓞 K) w') w' rfl]
    exact hmul w' _
  have hneg : ∀ w' : HeightOneSpectrum (𝓞 L), (-f' w').toENNReal =
      (auxDef_3661 K w' : ℝ≥0∞) * (-f (HeightOneSpectrum.under (𝓞 K) w')).toENNReal := fun w' => by
    rw [hf' (HeightOneSpectrum.under (𝓞 K) w') w' rfl, ← mul_neg]
    exact hmul w' _
  rw [tsum_congr hpos, tsum_congr hneg, finrank_ennreal_lem (L := L) fun w => (f w).toENNReal,
    finrank_ennreal_lem (L := L) fun w => (-f w).toENNReal,
    EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, ennreal_nnreal_eq_lem_16,
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (Nat.cast_nonneg _)) (EReal.coe_ne_top _)]

end aux_sym_5167.aux_sym_6953
