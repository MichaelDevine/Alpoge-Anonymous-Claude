module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41
public import Proofs.IntermediateField.IntermediateFieldTraceRingHomMem
public import Proofs.IntermediateField.IntermediateFieldIff
public import Proofs.MvPolynomial.MvpolyFinsetCoeffEq5

@[expose] public section
namespace aux_sym_5167.AuxNs416

theorem aux_lem_27986 : AuxNs4859 := by
  intro k K _ _ _ n e τ f hτ hf
  classical
  have aux_sym_7472 : ∀ (O : ValuationSubring K) (x : K), x ∈ O → O.valuation x ≤ 1 := fun O x hx =>
    (O.valuation_le_one_iff x).2 hx
  have h0 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O := by
    intro O hk hO
    have := hf O hk 1 le_rfl fun i => aux_sym_7472 O _ (hO i)
    rw [one_pow] at this
    exact (O.valuation_le_one_iff f).1 this
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) k,
      MvPolynomial.aeval τ P = (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) := by
    have := AuxNs4859.trace_mem_of_intermediate_field_alg_hom_lem hτ rfl h0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  refine ⟨P, fun i => ?_, hP.symm⟩
  have aux_sym_8036 : τ i ≠ 0 := hτ.ne_zero i
  have hmem : (τ i)⁻¹ ^ e ∈ IntermediateField.adjoin k (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))) e
  have h1 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) →
      (∀ j, Function.update τ i (τ i)⁻¹ j ∈ O) → f * (τ i)⁻¹ ^ e ∈ O := by
    intro O hk hO
    have hi : O.valuation (τ i)⁻¹ ≤ 1 := aux_sym_7472 O _ (by simpa using hO i)
    rw [map_inv₀] at hi
    have hpos : O.valuation (τ i) ≠ 0 := by simpa using aux_sym_8036
    have hB : 1 ≤ O.valuation (τ i) := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hi
    have hb : ∀ j, O.valuation (τ j) ≤ O.valuation (τ i) := by
      intro j
      by_cases hj : j = i
      · rw [hj]
      · exact (aux_sym_7472 O _ (by simpa [Function.update_of_ne hj] using hO j)).trans hB
    have hf' := hf O hk _ hB hb
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
    exact mul_inv_le_one_of_le₀ hf' zero_le
  have h2 := AuxNs4859.trace_mem_of_intermediate_field_alg_hom_lem (AuxNs4859.aux_lem_10950 hτ i)
    (AuxNs4859.intermediate_field_lem_31 τ i).symm h1
  let c : IntermediateField.adjoin k (Set.range τ) := ⟨(τ i)⁻¹ ^ e, hmem⟩
  have aux_sym_2955 : f * (τ i)⁻¹ ^ e = c • f := by
    rw [mul_comm]; rfl
  rw [aux_sym_2955, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at h2
  exact AuxNs4859.le_of_mvpoly_aeval_lem_2 hτ i e P h2

end aux_sym_5167.AuxNs416
