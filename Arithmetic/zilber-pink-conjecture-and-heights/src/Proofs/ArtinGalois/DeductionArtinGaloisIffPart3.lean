import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18

namespace Deduction

namespace ArtinGaloisNs1706

namespace ArtinGaloisNs86

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem artin_galois_iff_of_ideal_lem_4 (Q : Ideal (𝓞 M)) [Q.IsMaximal] :
    IsInfPlaceIdealIdealExistsPred K M (Q.under (𝓞 K)) ↔ Q.inertia Gal(M/K) ≠ ⊥ := by
  constructor
  · rintro ⟨Q', h_mvpoly_poly_eq_hyp_22, h_step_hyp_59834, h_step_hyp_52072⟩
    have : Q'.IsPrime := h_mvpoly_poly_eq_hyp_22.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q Q'
      h_step_hyp_59834.symm
    intro hbot
    apply h_step_hyp_52072
    rw [hg, Ideal.inertia_smul, hbot, Subgroup.map_bot]
  · intro h
    exact ⟨Q, inferInstance, rfl, h⟩

theorem artin_galois_eq_of_ideal_lem_64 (χ : Gal(M/K) →* ℂˣ) {Q : Ideal (𝓞 M)} [Q.IsMaximal] {τ : Gal(M/K)}
    (hQ : ¬ IsInfPlaceIdealIdealExistsPred K M (Q.under (𝓞 K))) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    χ (convexMeasureDef_12 K M (Q.under (𝓞 K))) = χ τ := by
  have hI : Q.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hQ ((artin_galois_iff_of_ideal_lem_4 Q).2 h)
  have hex : ∃ σ : Gal(M/K), ∃ Q' : Ideal (𝓞 M), Q'.IsMaximal ∧
      Q'.under (𝓞 K) = Q.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ Q' :=
    ⟨τ, Q, inferInstance, rfl, hτ⟩
  unfold convexMeasureDef_12
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_mvpoly_poly_eq_hyp_22, h_step_hyp_59834, hσ⟩ := hex.choose_spec
  have : Q'.IsPrime := h_mvpoly_poly_eq_hyp_22.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q' Q h_step_hyp_59834
  have h2 := hσ.conj g
  rw [← hg] at h2
  have hcj : g * hex.choose * g⁻¹ = τ := by
    have hm := h2.mul_inv_mem_inertia hτ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact hm
  rw [← hcj, map_mul, map_mul, map_inv, mul_comm (χ g) (χ _), mul_inv_cancel_right]

end

end ArtinGaloisNs86

end ArtinGaloisNs1706

end Deduction
