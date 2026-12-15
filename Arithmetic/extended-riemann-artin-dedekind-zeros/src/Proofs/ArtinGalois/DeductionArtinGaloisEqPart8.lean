import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

theorem artin_galois_eq_of_galois_ideal_lem_4 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] (core_arithmetic_prop_lem_2620 : Q.inertia Gal(L/K) = ⊥) (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    convexMeasureDef_12 K L (Q.under (𝓞 K)) = σ := by
  classical
  have hex : ∃ σ : Gal(L/K), ∃ Q' : Ideal (𝓞 L), Q'.IsMaximal ∧ Q'.under (𝓞 K) = Q.under (𝓞 K) ∧
      IsArithFrobAt (𝓞 K) σ Q' := ⟨σ, Q, inferInstance, rfl, hσ⟩
  rw [convexMeasureDef_12, dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', h_step_hyp_44532, h_prime_hyp_10, hσ'⟩ := hex.choose_spec
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have h_prime_hyp_4 : Q'.IsPrime := h_step_hyp_44532.isPrime
  open scoped Pointwise in
  obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) Q Q'
    h_prime_hyp_10.symm
  open scoped Pointwise in
  have hc : IsArithFrobAt (𝓞 K) (τ * σ * τ⁻¹) (τ • Q) := hσ.conj τ
  have hcs : τ * σ * τ⁻¹ = σ := by rw [hab τ σ, mul_inv_cancel_right]
  rw [hcs, ← hτ] at hc
  have hmem := hσ'.mul_inv_mem_inertia hc
  open scoped Pointwise in
  have h_le_hyp_178 : Q'.inertia Gal(L/K) = ⊥ := by
    rw [hτ, Ideal.inertia_smul, core_arithmetic_prop_lem_2620, Subgroup.map_bot]
  rw [h_le_hyp_178, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem

theorem artin_galois_eq_of_galois_ideal_lem_10 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {p : Ideal (𝓞 K)} (hp : ¬ IsInfPlaceIdealIdealExistsPred K L p)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hQ : Q.under (𝓞 K) = p) : Q.inertia Gal(L/K) = ⊥ := by
  by_contra h
  exact hp ⟨Q, inferInstance, hQ, h⟩

theorem artin_galois_prop_of_galois_ideal_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K L p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hQ : Q.under (𝓞 K) = p) : IsArithFrobAt (𝓞 K) (convexMeasureDef_12 K L p) Q := by
  have hQp : Q.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have : Finite ((𝓞 L) ⧸ Q) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have core_arithmetic_prop_lem_2620 := artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q hQ
  subst hQ
  rw [artin_galois_eq_of_galois_ideal_lem_4 hab Q core_arithmetic_prop_lem_2620 σ hσ]
  exact hσ

end

end ArtinGaloisNs1706

end Deduction
