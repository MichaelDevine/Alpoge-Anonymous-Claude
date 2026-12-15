module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
public import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq

@[expose] public section
namespace Arithmetic2.CompleteVarieties

theorem val_le_lem_260 : ArtinGaloisNs2226 := by
  intro k K _ _ _ n e τ f hτ hf
  classical
  have core_arithmetic_prop_lem_2620 : ∀ (O : ValuationSubring K) (x : K), x ∈ O → O.valuation x ≤ 1 := fun O x hx =>
    (O.valuation_le_one_iff x).2 hx
  have h0 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O := by
    intro O hk hO
    have := hf O hk 1 le_rfl fun i => core_arithmetic_prop_lem_2620 O _ (hO i)
    rw [one_pow] at this
    exact (O.valuation_le_one_iff f).1 this
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) k,
      MvPolynomial.aeval τ P = (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) := by
    have := ArtinGaloisNs2226.artin_galois_mem_lem_562 hτ rfl h0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  refine ⟨P, fun i => ?_, hP.symm⟩
  have coeff_ne_zero_of_val_lem : τ i ≠ 0 := hτ.ne_zero i
  have hmem : (τ i)⁻¹ ^ e ∈ IntermediateField.adjoin k (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))) e
  have h1 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) →
      (∀ j, Function.update τ i (τ i)⁻¹ j ∈ O) → f * (τ i)⁻¹ ^ e ∈ O := by
    intro O hk hO
    have hi : O.valuation (τ i)⁻¹ ≤ 1 := core_arithmetic_prop_lem_2620 O _ (by simpa using hO i)
    rw [map_inv₀] at hi
    have hpos : O.valuation (τ i) ≠ 0 := by simpa using coeff_ne_zero_of_val_lem
    have hB : 1 ≤ O.valuation (τ i) := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hi
    have hb : ∀ j, O.valuation (τ j) ≤ O.valuation (τ i) := by
      intro j
      by_cases hj : j = i
      · rw [hj]
      · exact (core_arithmetic_prop_lem_2620 O _ (by simpa [Function.update_of_ne hj] using hO j)).trans hB
    have hf' := hf O hk _ hB hb
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
    exact mul_inv_le_one_of_le₀ hf' zero_le
  have h2 := ArtinGaloisNs2226.artin_galois_mem_lem_562 (ArtinGaloisNs2226.artin_galois_prop_lem_1074 hτ i)
    (ArtinGaloisNs2226.artin_galois_eq_lem_5280 τ i).symm h1
  let c : IntermediateField.adjoin k (Set.range τ) := ⟨(τ i)⁻¹ ^ e, hmem⟩
  have supp_deg_mem_lem : f * (τ i)⁻¹ ^ e = c • f := by
    rw [mul_comm]; rfl
  rw [supp_deg_mem_lem, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at h2
  exact ArtinGaloisNs2226.deg_le_of_mvpoly_poly_lem_8 hτ i e P h2

end Arithmetic2.CompleteVarieties
