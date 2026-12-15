import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8
import Proofs.ArtinGalois.DeductionCardLe196
import Proofs.ArtinGalois.DeductionIdealNormIdealPart3

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem ideal_eq_of_galois_lem_4 {K M : Type} [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (hab : ∀ a b : Gal(M/K), a * b = b * a)
    (D : Subgroup Gal(M/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K M p) :
    convexMeasureDef_12 K M p ∈ D ↔ ∃ P : Ideal (𝓞 (IntermediateField.fixedField D)), P.IsMaximal ∧
      Ideal.relNorm (𝓞 K) P = p := by
  set F := IntermediateField.fixedField D with h_step_hyp_33128
  constructor
  · intro hF
    obtain ⟨P', h_step_hyp_56786, h_step_hyp_8668⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have hP' : P'.under (𝓞 K) = p := (Ideal.over_def P' p).symm
    obtain ⟨h1, -, -⟩ := ideal_eq_of_galois_lem hab D hp h_sum_eq_zero_hyp hF P' hP'
    exact ⟨P'.under (𝓞 F), Ideal.IsMaximal.under _ P', h1⟩
  · rintro ⟨P, h_step_hyp_2918, h_mem_hyp_3346⟩
    have h_val_hyp_196 : P.under (𝓞 K) = p := by
      have hle : p ≤ P.under (𝓞 K) := by rw [← h_mem_hyp_3346]; exact Ideal.relNorm_le_comap (𝓞 K) P
      have coeff_ne_zero_of_val_lem : P.under (𝓞 K) ≠ ⊤ := (Ideal.IsMaximal.under (𝓞 K) P).ne_top
      exact (hp.eq_of_le coeff_ne_zero_of_val_lem hle).symm
    have : P.LiesOver p := ⟨h_val_hyp_196.symm⟩
    have hf : P.inertiaDeg (𝓞 K) = 1 := by
      have h := Ideal.relNorm_eq_pow_of_isMaximal P p
      rw [h_mem_hyp_3346] at h
      have h2 := congrArg Ideal.absNorm h
      rw [map_pow] at h2
      have hp0 : p ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
      have IsSumExistsPred28 : 2 ≤ Ideal.absNorm p := by
        have a0 : Ideal.absNorm p ≠ 0 := fun h => hp0 (Ideal.absNorm_eq_zero_iff.mp h)
        have a1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
        omega
      exact (Nat.pow_right_injective IsSumExistsPred28 (by simpa using h2.symm))
    obtain ⟨Q, h_step_hyp_44898, h_le_hyp_1082⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hQP : Q.under (𝓞 F) = P := (Ideal.over_def Q P).symm
    have h_ne_zero_hyp_738 : Q.under (𝓞 K) = p := by rw [← Ideal.under_under Q (B := 𝓞 F), hQP, h_val_hyp_196]
    have : Q.IsPrime := h_step_hyp_44898.isPrime
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) Gal(M/F) Q
    have hτ := artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q h_ne_zero_hyp_738
    have hmem := artin_galois_mem_of_galois_ideal_lem_2 Q σ hσ (convexMeasureDef_12 K M p) hτ
    rw [hQP, hf, pow_one, artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q h_ne_zero_hyp_738, Subgroup.mem_bot,
      mul_inv_eq_one] at hmem
    rw [← hmem, ← IntermediateField.fixingSubgroup_fixedField D, ← h_step_hyp_33128,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩

end

end ArtinGaloisNs1706

end Deduction
