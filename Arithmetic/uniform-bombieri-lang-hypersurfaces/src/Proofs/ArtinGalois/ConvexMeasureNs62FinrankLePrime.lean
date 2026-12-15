module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
import Proofs.AbelianHeights.CorollariesIdealNormIdealPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem finrank_le_of_prime_spectrum_prime_lem {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l.Prime) {x : L} (hx : x ∈ E) (h : 0 < valPrimeSpectrumDef_6 w x) :
    valPrimeSpectrumDef_6 w (l : L) ≤ finrank ℚ E * valPrimeSpectrumDef_6 w x := by
  let u : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), Ideal.IsPrime.under _ _, Ideal.IsIntegral.under_ne_bot (𝓞 E) w.ne_bot⟩
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have h_step_hyp_30152 (y : E) : valPrimeSpectrumDef_6 w (algebraMap E L y) =
      (u.asIdeal.ramificationIdx' w.asIdeal : ℤ) * valPrimeSpectrumDef_6 u y := by
    simp only [valPrimeSpectrumDef_6, ← HeightOneSpectrum.valuation_liesOver L u w y, WithZero.log_pow,
      nsmul_eq_mul, mul_neg]
  set e : ℕ := u.asIdeal.ramificationIdx' w.asIdeal
  have hx' : valPrimeSpectrumDef_6 w x = e * valPrimeSpectrumDef_6 u ⟨x, hx⟩ := h_step_hyp_30152 ⟨x, hx⟩
  have hl' : valPrimeSpectrumDef_6 w (l : L) = e * valPrimeSpectrumDef_6 u (l : E) := by rw [← h_step_hyp_30152, map_natCast]
  have hpos : 0 < valPrimeSpectrumDef_6 u ⟨x, hx⟩ := by
    rw [hx'] at h
    exact pos_of_mul_pos_right h (by positivity)
  have hle : valPrimeSpectrumDef_6 u (l : E) ≤ finrank ℚ E := by
    by_cases hlu : (l : 𝓞 E) ∈ u.asIdeal
    · exact (finrank_le_of_prime_spectrum_ideal_lem u hl hlu).2
    · have h0 : valPrimeSpectrumDef_6 u (l : E) = 0 := by
        rw [valPrimeSpectrumDef_6, ← map_natCast (algebraMap (𝓞 E) E) l, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2 hlu, WithZero.log_one, neg_zero]
      rw [h0]
      positivity
  rw [hl', hx']
  have he : (0 : ℤ) ≤ e := by positivity
  calc (e : ℤ) * valPrimeSpectrumDef_6 u (l : E) ≤ e * finrank ℚ E := mul_le_mul_of_nonneg_left hle he
    _ ≤ e * (finrank ℚ E * valPrimeSpectrumDef_6 u ⟨x, hx⟩) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hpos) he
    _ = finrank ℚ E * (e * valPrimeSpectrumDef_6 u ⟨x, hx⟩) := by ring

theorem finrank_le_lem_148 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] (a b : F →+* L) (x : F) :
    ∃ E : IntermediateField ℚ L, a x ∈ E ∧ b x ∈ E ∧ finrank ℚ E ≤ finrank ℚ F ^ 2 := by
  let a' := a.toRatAlgHom
  let b' := b.toRatAlgHom
  refine ⟨a'.fieldRange ⊔ b'.fieldRange, (le_sup_left : a'.fieldRange ≤ _) ⟨x, rfl⟩,
    (le_sup_right : b'.fieldRange ≤ _) ⟨x, rfl⟩, ?_⟩
  refine (IntermediateField.finrank_sup_le _ _).trans (le_of_eq ?_)
  rw [← a'.equivFieldRange.toLinearEquiv.finrank_eq, ← b'.equivFieldRange.toLinearEquiv.finrank_eq,
    sq]

end Corollaries.ConvexMeasureNs62
