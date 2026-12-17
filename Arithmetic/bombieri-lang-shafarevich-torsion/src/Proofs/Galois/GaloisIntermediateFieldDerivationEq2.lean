import Proofs.Galois.GaloisValuationDerivationEq

namespace aux_sym_5167.AuxNs5216.AuxNs6169

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem aux_eq_lem_310 {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    aux_sym_7139 k (y * z) = aux_sym_7139 k y + aux_sym_7139 k z := by
  simp only [aux_sym_7139, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  rw [add_comm]
  congr 2 <;> field_simp

private theorem aux_mem_lem_2579 (O : ValuationSubring E) {T : Set E} {γ : E} (hγ : γ ≠ 0)
    (h_step_3007 : aux_sym_7139 k γ ∈ aux_decl_422 k O T) (n : ℕ) : aux_sym_7139 k (γ ^ n) ∈ aux_decl_422 k O T := by
  induction n with
  | zero => simp [aux_sym_7139]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_310 (pow_ne_zero n hγ) hγ]
    exact add_mem ih h_step_3007

private theorem kaehler_mem_lem_3 (O : ValuationSubring E) {T : Set E} {x y : E}
    (hy : aux_sym_7139 k y ∈ aux_decl_422 k O T) (aux_sym_6589 : O.valuation y ≤ O.valuation x) :
    x⁻¹ • KaehlerDifferential.D k E y ∈ aux_decl_422 k O T := by
  have hD : KaehlerDifferential.D k E y = y • aux_sym_7139 k y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [aux_sym_7139, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have hO : x⁻¹ * y ∈ O := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [O.zero_mem]
    · rw [← O.valuation_le_one_iff, map_mul]
      calc O.valuation x⁻¹ * O.valuation y ≤ O.valuation x⁻¹ * O.valuation x := by gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  rw [hD, smul_smul]
  exact (aux_decl_422 k O T).smul_mem (⟨x⁻¹ * y, hO⟩ : O) hy

theorem alg_hom_mem_of_galois_intermediate_field_lem
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ)
    {x : E} (hx : x ∈ IntermediateField.adjoin K {γ}) :
    aux_sym_7139 k x ∈ aux_decl_422 k O (Set.range (algebraMap K E)) := by
  classical
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  obtain ⟨q, aux_sym_8921, rfl⟩ : ∃ q : K[X], q.natDegree < (minpoly K γ).natDegree ∧ aeval γ q = x := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q₀, rfl⟩ := hx
    exact ⟨q₀ %ₘ minpoly K γ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K γ),
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K γ)⟩
  obtain ⟨hcard, aux_sym_5102, h_step_36671, hS⟩ := poly_alg_hom_ne_of_galois_lem O hσ hsep
  have hbound :
      ∀ j, O.valuation (algebraMap K E (q.coeff j) * γ ^ j) ≤ O.valuation (aeval γ q) := by
    intro j
    have h := coeff_le_of_poly_finset_lem O _ hγ h_step_36671 hS
      (p := q.map (algebraMap K E)) (by rw [natDegree_map, hcard]; exact aux_sym_8921)
      (M := O.valuation (aeval γ q)) ?_ j
    · rwa [coeff_map] at h
    · intro r hr
      obtain ⟨σ, rfl⟩ := aux_sym_5102 r hr
      rw [eval_map_algebraMap, aeval_algHom_apply]
      exact (aux_eq_lem_1249 O σ (hσ σ) _).le
  have h_step_3007 := alg_hom_mem_of_galois_lem (k := k) O hσ hγ hsep
  have hsum := aeval_eq_sum_range (p := q) γ
  simp_rw [Algebra.smul_def] at hsum
  rw [aux_sym_7139]
  conv => enter [2, 2, 2]; rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => kaehler_mem_lem_3 O ?_ (hsum ▸ hbound j)
  rcases eq_or_ne (q.coeff j) 0 with h0 | h0
  · simp [h0, aux_sym_7139]
  · rw [aux_eq_lem_310 ((_root_.map_ne_zero _).mpr h0) (pow_ne_zero j hγ)]
    exact add_mem (Submodule.subset_span ⟨_, ⟨q.coeff j, rfl⟩, rfl⟩) (aux_mem_lem_2579 O hγ h_step_3007 j)

end aux_sym_5167.AuxNs5216.AuxNs6169
