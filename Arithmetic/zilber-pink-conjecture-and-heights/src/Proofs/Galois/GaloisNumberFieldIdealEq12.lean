import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldPlaceEq44

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem subgroup_card_eq_lem_2 (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (aux_sym_6589 : v ∈ galoisNumberFieldIdealDef σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨aux_sym_9284, h_step_20069, h_step_25179, h_step_9599, h_step_13356⟩ := aux_sym_6589
  have : aux_sym_9284.IsPrime := h_step_20069.isPrime
  have h_step_15066 : aux_sym_9284 ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← h_step_25179, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have h_step_31922 : ∀ g : Gal(L/K), g • aux_sym_9284 ≠ ⊥ := by
    intro g h
    apply h_step_15066
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have h_step_17042 : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) aux_sym_9284 := by
    ext I
    constructor
    · rintro ⟨Q, ⟨h_step_40344, h_step_38780, h_step_270⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        aux_sym_9284 Q.asIdeal (by rw [h_step_25179, h_step_40344])
      have h1 := h_step_13356.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := eq_of_ideal_lem_70 h_step_38780 h1 h_step_270
      have h_step_25692 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, h_step_25692⟩, hg.symm⟩
    · rintro ⟨⟨g, h_step_25692⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp h_step_25692, mul_inv_cancel_right]
      refine ⟨⟨g • aux_sym_9284, inferInstance, h_step_31922 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • aux_sym_9284).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact h_step_25179
      · change (g • aux_sym_9284).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, h_step_9599, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • aux_sym_9284)
        have h3 := h_step_13356.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) aux_sym_9284 =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← subgroup_eq_of_ideal_lem h_step_9599 h_step_13356, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h_step_17042).toEquiv, Subgroup.index_mul_card]

end

end AuxNs4586
end AuxNs288
