import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq44

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs428

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem iff_of_ideal_lem_23 (Q : Ideal (𝓞 M)) [Q.IsMaximal] :
    idealDef_114 K M (Q.under (𝓞 K)) ↔ Q.inertia Gal(M/K) ≠ ⊥ := by
  constructor
  · rintro ⟨Q', h_step_20851, h_step_52932, h_step_46106⟩
    have : Q'.IsPrime := h_step_20851.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q Q'
      h_step_52932.symm
    intro hbot
    apply h_step_46106
    rw [hg, Ideal.inertia_smul, hbot, Subgroup.map_bot]
  · intro h
    exact ⟨Q, inferInstance, rfl, h⟩

theorem eq_of_ideal_complex_lem_4 (χ : Gal(M/K) →* ℂˣ) {Q : Ideal (𝓞 M)} [Q.IsMaximal] {τ : Gal(M/K)}
    (hQ : ¬ idealDef_114 K M (Q.under (𝓞 K))) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    χ (aux_decl_111 K M (Q.under (𝓞 K))) = χ τ := by
  have hI : Q.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hQ ((iff_of_ideal_lem_23 Q).2 h)
  have hex : ∃ σ : Gal(M/K), ∃ Q' : Ideal (𝓞 M), Q'.IsMaximal ∧
      Q'.under (𝓞 K) = Q.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ Q' :=
    ⟨τ, Q, inferInstance, rfl, hτ⟩
  unfold aux_decl_111
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_step_20851, h_step_52932, hσ⟩ := hex.choose_spec
  have : Q'.IsPrime := h_step_20851.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q' Q h_step_52932
  have h2 := hσ.conj g
  rw [← hg] at h2
  have hcj : g * hex.choose * g⁻¹ = τ := by
    have hm := h2.mul_inv_mem_inertia hτ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact hm
  rw [← hcj, map_mul, map_mul, map_inv, mul_comm (χ g) (χ _), mul_inv_cancel_right]

end

end AuxNs428

end AuxNs3766

end AuxNs288
