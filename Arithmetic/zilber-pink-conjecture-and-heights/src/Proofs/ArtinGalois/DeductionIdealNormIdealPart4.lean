import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGalois1438
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart12

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_norm_ideal_exists_of_prime_spectrum_lem_2 {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (artinGaloisDef_1438 σ)))
    (hw : w ∈ primeSpectrumGaloisDef (primeSpectrumDef_8 σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (artinGaloisDef_1438 σ))) :
    ∃ Q ∈ IsPrimeSpectrumIdealNormIdealLePred10 σ (Ideal.absNorm w.asIdeal), primeSpectrumDef_26 (artinGaloisDef_1438 σ) Q = w := by
  obtain ⟨Q, h_eq_hyp_5318, h_mem_hyp_2872, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have h_eq_hyp_134 : Q.ramificationIdx (𝓞 (artinGaloisDef_1438 σ)) = 1 :=
    (artin_galois_iff_of_ideal_lem_10 (K := artinGaloisDef_1438 σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨h_mem_hyp_2872.symm⟩
  have h_eq_hyp_6798 : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, h_eq_hyp_134]
  have h_eq_hyp_7032 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [h_eq_hyp_6798] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := artin_galois_iff_of_ideal_lem_10.mpr h_eq_hyp_7032
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← h_mem_hyp_2872, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (artinGaloisDef_1438 σ) ⧸ Q.under (𝓞 (artinGaloisDef_1438 σ))) := by
    rw [h_mem_hyp_2872, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have h_step_hyp_24142 : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (card_eq_lem_406 σ (x : L)).symm
  refine ⟨⟨Q, h_eq_hyp_5318.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, h_step_hyp_24142, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext h_mem_hyp_2872

end

end ArtinGaloisNs2122
end Deduction
