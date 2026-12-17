import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisIntermediateFieldNumberField52
import Proofs.Galois.GaloisNumberFieldPlaceEq44
import Proofs.Galois.GaloisNumberFieldIdeal16

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem ideal_eq_of_prime_lem_2 {σ : Gal(L/K)} (w : HeightOneSpectrum (𝓞 (intermediateFieldSubgroupDef_2 σ)))
    (hw : w ∈ galoisNumberFieldIdealDef (intermediateFieldSubgroupDef σ)) (hp : (Ideal.absNorm w.asIdeal).Prime)
    (hd : ¬ w.asIdeal ∣ differentIdeal ℤ (𝓞 (intermediateFieldSubgroupDef_2 σ))) :
    ∃ Q ∈ idealDef_78 σ (Ideal.absNorm w.asIdeal), idealDef_38 (intermediateFieldSubgroupDef_2 σ) Q = w := by
  obtain ⟨Q, h_step_30683, h_step_37359, hIE, hFE⟩ := hw
  have hw1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [dvd_differentIdeal_iff, not_not] at hd
    exact w.asIdeal.ramificationIdx_eq_one ℤ
  have h_step_852 : Q.ramificationIdx (𝓞 (intermediateFieldSubgroupDef_2 σ)) = 1 :=
    (iff_of_ideal_lem_28 (K := intermediateFieldSubgroupDef_2 σ) (L := L)).mp hIE
  have : Q.LiesOver w.asIdeal := ⟨h_step_37359.symm⟩
  have h_step_39029 : Q.ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal Q, hw1, h_step_852]
  have h_step_40344 : Q.ramificationIdx (𝓞 K) = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) (Q.under (𝓞 K)) Q
    rw [h_step_39029] at h
    exact (mul_eq_one.mp h.symm).2
  have hIK : Q.inertia Gal(L/K) = ⊥ := iff_of_ideal_lem_28.mpr h_step_40344
  have hvw : w.asIdeal.under (𝓞 K) = Q.under (𝓞 K) := by rw [← h_step_37359, Ideal.under_under]
  have : w.asIdeal.LiesOver (Q.under (𝓞 K)) := ⟨hvw.symm⟩
  have hN : Ideal.absNorm (Q.under (𝓞 K)) = Ideal.absNorm w.asIdeal := by
    have h := Ideal.absNorm_pow_inertiaDeg (Q.under (𝓞 K)) w.asIdeal
    exact ((hp.pow_eq_iff).mp h).1
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) =
      Nat.card (𝓞 (intermediateFieldSubgroupDef_2 σ) ⧸ Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) := by
    rw [h_step_37359, ← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, hN]
  have h_step_21389 : IsArithFrobAt (𝓞 K) σ Q := by
    intro x
    have h := hFE x
    rw [hcard]
    convert h using 2
    exact RingOfIntegers.ext (aux_eq_lem_9547 σ (x : L)).symm
  refine ⟨⟨Q, h_step_30683.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, ⟨hIK, h_step_21389, ?_⟩, ?_⟩
  · show (Ideal.absNorm (Q.under (𝓞 K)) : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ)
    rw [hN]
  · exact HeightOneSpectrum.ext h_step_37359

end

end AuxNs4586
end AuxNs288
