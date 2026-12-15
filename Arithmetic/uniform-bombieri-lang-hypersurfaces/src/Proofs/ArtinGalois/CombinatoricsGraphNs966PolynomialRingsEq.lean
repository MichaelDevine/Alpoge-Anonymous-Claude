import Proofs.ArtinGalois.CombinatoricsGraphNs966DerivEqZero

namespace Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem polynomial_rings_eq_lem_116 {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    primeDef_174 k (y * z) = primeDef_174 k y + primeDef_174 k z := by
  simp only [primeDef_174, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  rw [add_comm]
  congr 2 <;> field_simp

private theorem artin_galois_mem_lem_1304 (O : ValuationSubring E) {T : Set E} {γ : E} (hγ : γ ≠ 0)
    (h_le_hyp_838 : primeDef_174 k γ ∈ submodule_eq_lem_8 k O T) (n : ℕ) : primeDef_174 k (γ ^ n) ∈ submodule_eq_lem_8 k O T := by
  induction n with
  | zero => simp [primeDef_174]
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_116 (pow_ne_zero n hγ) hγ]
    exact add_mem ih h_le_hyp_838

private theorem artin_galois_mem_of_val_lem_30 (O : ValuationSubring E) {T : Set E} {x y : E}
    (hy : primeDef_174 k y ∈ submodule_eq_lem_8 k O T) (core_arithmetic_eq_lem_15176 : O.valuation y ≤ O.valuation x) :
    x⁻¹ • KaehlerDifferential.D k E y ∈ submodule_eq_lem_8 k O T := by
  have hD : KaehlerDifferential.D k E y = y • primeDef_174 k y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [primeDef_174, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have hO : x⁻¹ * y ∈ O := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [O.zero_mem]
    · rw [← O.valuation_le_one_iff, map_mul]
      calc O.valuation x⁻¹ * O.valuation y ≤ O.valuation x⁻¹ * O.valuation x := by gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  rw [hD, smul_smul]
  exact (submodule_eq_lem_8 k O T).smul_mem (⟨x⁻¹ * y, hO⟩ : O) hy

theorem artin_galois_mem_of_galois_val_lem
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ)
    {x : E} (hx : x ∈ IntermediateField.adjoin K {γ}) :
    primeDef_174 k x ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  classical
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  obtain ⟨q, IsPolyCoeffNatDegLePred6, rfl⟩ : ∃ q : K[X], q.natDegree < (minpoly K γ).natDegree ∧ aeval γ q = x := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q₀, rfl⟩ := hx
    exact ⟨q₀ %ₘ minpoly K γ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K γ),
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K γ)⟩
  obtain ⟨hcard, witt_subspace_prop_of_mvpoly_poly_lem_138, h_mem_hyp_2832, hS⟩ := card_nat_deg_exists_of_galois_lem O hσ hsep
  have hbound :
      ∀ j, O.valuation (algebraMap K E (q.coeff j) * γ ^ j) ≤ O.valuation (aeval γ q) := by
    intro j
    have h := coeff_val_le_of_card_nat_deg_lem O _ hγ h_mem_hyp_2832 hS
      (p := q.map (algebraMap K E)) (by rw [natDegree_map, hcard]; exact IsPolyCoeffNatDegLePred6)
      (M := O.valuation (aeval γ q)) ?_ j
    · rwa [coeff_map] at h
    · intro r hr
      obtain ⟨σ, rfl⟩ := witt_subspace_prop_of_mvpoly_poly_lem_138 r hr
      rw [eval_map_algebraMap, aeval_algHom_apply]
      exact (val_eq_lem_26 O σ (hσ σ) _).le
  have h_le_hyp_838 := artin_galois_mem_of_galois_val_lem_2 (k := k) O hσ hγ hsep
  have hsum := aeval_eq_sum_range (p := q) γ
  simp_rw [Algebra.smul_def] at hsum
  rw [primeDef_174]
  conv => enter [2, 2, 2]; rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => artin_galois_mem_of_val_lem_30 O ?_ (hsum ▸ hbound j)
  rcases eq_or_ne (q.coeff j) 0 with h0 | h0
  · simp [h0, primeDef_174]
  · rw [polynomial_rings_eq_lem_116 ((_root_.map_ne_zero _).mpr h0) (pow_ne_zero j hγ)]
    exact add_mem (Submodule.subset_span ⟨_, ⟨q.coeff j, rfl⟩, rfl⟩) (artin_galois_mem_lem_1304 O hγ h_le_hyp_838 j)

end Arithmetic2.WittSubspaceNs904.CombinatoricsGraphNs966
