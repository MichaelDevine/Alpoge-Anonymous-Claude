import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prime_spectrum_ideal_card_eq_lem (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (core_arithmetic_eq_lem_15176 : v ∈ primeSpectrumGaloisDef σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨CoreArithmeticNs3418, h_step_hyp_22690, h_step_hyp_28476, h_step_hyp_10928, h_step_hyp_15128⟩ := core_arithmetic_eq_lem_15176
  have : CoreArithmeticNs3418.IsPrime := h_step_hyp_22690.isPrime
  have h_ne_zero_hyp_518 : CoreArithmeticNs3418 ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← h_step_hyp_28476, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have h_step_hyp_36190 : ∀ g : Gal(L/K), g • CoreArithmeticNs3418 ≠ ⊥ := by
    intro g h
    apply h_ne_zero_hyp_518
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have h_le_hyp_4698 : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) CoreArithmeticNs3418 := by
    ext I
    constructor
    · rintro ⟨Q, ⟨h_eq_hyp_7032, h_lt_hyp_1592, h_step_hyp_342⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        CoreArithmeticNs3418 Q.asIdeal (by rw [h_step_hyp_28476, h_eq_hyp_7032])
      have h1 := h_step_hyp_15128.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := artin_galois_eq_of_ideal_lem_52 h_lt_hyp_1592 h1 h_step_hyp_342
      have h_lt_hyp_1028 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, h_lt_hyp_1028⟩, hg.symm⟩
    · rintro ⟨⟨g, h_lt_hyp_1028⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp h_lt_hyp_1028, mul_inv_cancel_right]
      refine ⟨⟨g • CoreArithmeticNs3418, inferInstance, h_step_hyp_36190 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • CoreArithmeticNs3418).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact h_step_hyp_28476
      · change (g • CoreArithmeticNs3418).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, h_step_hyp_10928, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • CoreArithmeticNs3418)
        have h3 := h_step_hyp_15128.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) CoreArithmeticNs3418 =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← artin_galois_eq_of_ideal_lem_40 h_step_hyp_10928 h_step_hyp_15128, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_le_hyp_4698).toEquiv, Subgroup.index_mul_card]

end

end ArtinGaloisNs2122
end Deduction
