import Proofs.ArtinGalois.SchemesCurvesNs718DerivEq844
import Proofs.SchemesCurves.SchemesCurvesNs718SchemesCurvesExists
import Proofs.SchemesCurves.SchemesCurvesNs718Exists38

open KaehlerDifferential

namespace Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem artin_galois_mem_of_val_lem_22 (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    primeDef_174 k w ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, h_step_hyp_35298, h_eq_hyp_642⟩ := core_arithmetic_eq_of_ideal_prime_lem_2 (k := k) (K := K) O hk
  have h_ne_zero_hyp_2022 : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : primeDef_174 k θ ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := artin_galois_mem_of_galois_val_lem_4 O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (h_step_hyp_35298 σ hσ)
    · exact Or.inr (h_eq_hyp_642 σ hσ)
  have h2 : primeDef_174 k (θ * w) ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) :=
    artin_galois_mem_of_galois_val_lem_4 O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, h_step_hyp_35298 σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (h_eq_hyp_642 σ hσ) (hconj σ)
  have e : primeDef_174 k w = primeDef_174 k (θ * w) - primeDef_174 k θ := by rw [polynomial_rings_eq_lem_116 h_ne_zero_hyp_2022 hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem artin_galois_mem_of_val_lem_50 (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    primeDef_174 k y ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := log_sum_ne_zero_lem (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have h_eq_hyp_352 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have h_ne_zero_hyp_1246 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : primeDef_174 k (y - c)⁻¹ ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) :=
    artin_galois_mem_of_val_lem_22 hk hs (fun σ hσ => by rw [h_ne_zero_hyp_1246, hfix σ hσ]) fun σ => by
      rw [h_ne_zero_hyp_1246]
      exact (h_eq_hyp_352 σ).2.1
  have h2 : primeDef_174 k ((y - c)⁻¹ * y) ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) :=
    artin_galois_mem_of_val_lem_22 hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, h_ne_zero_hyp_1246, hfix σ hσ]) fun σ => by
      rw [map_mul, h_ne_zero_hyp_1246, mul_comm]
      exact (h_eq_hyp_352 σ).2.2.1
  have e : primeDef_174 k y = primeDef_174 k ((y - c)⁻¹ * y) - primeDef_174 k (y - c)⁻¹ := by rw [polynomial_rings_eq_lem_116 hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end Arithmetic2.WittSubspaceNs904.SchemesCurvesNs718

namespace Arithmetic2.WittSubspaceNs904

open SchemesCurvesNs718

theorem abs_eq_lem_154 : GaloisStruct16 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [primeDef_174]
  obtain ⟨e, a, b, he, ha, hb, core_arithmetic_eq_lem_15176⟩ := val_exists_lem_38 (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with h_step_hyp_2108
  have hw : O.valuation w = 1 := by rw [h_step_hyp_2108, map_div₀, core_arithmetic_eq_lem_15176, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h_step_hyp_12046 : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [h_step_hyp_2108, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have h_deg_hyp_22 := artin_galois_mem_of_val_lem_50 hk hw h_step_hyp_12046
  have mvpoly_poly_tot_deg_le_lem_206 : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [h_step_hyp_2108]
    field_simp
  have hsum : primeDef_174 k (algebraMap K E b) + e • primeDef_174 k y = primeDef_174 k (algebraMap K E a) + primeDef_174 k w := by
    rw [← abs_sum_prod_ne_zero_lem_2 hy0, ← polynomial_rings_eq_lem_116 hb' (pow_ne_zero e hy0), mvpoly_poly_tot_deg_le_lem_206, polynomial_rings_eq_lem_116 ha' hw0]
  have hmem : e • primeDef_174 k y ∈ submodule_eq_lem_8 k O (Set.range (algebraMap K E)) := by
    have e2 : e • primeDef_174 k y = primeDef_174 k (algebraMap K E a) + primeDef_174 k w - primeDef_174 k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (artin_galois_mem_of_galois_finrank_lem ⟨a, rfl⟩) h_deg_hyp_22) (artin_galois_mem_of_galois_finrank_lem ⟨b, rfl⟩)
  have h_eq_hyp_7886 := val_eq_lem_12 (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_eq_hyp_7886]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_eq_hyp_7886, inv_one])
  have matrix_linear_eq_lem_9940 : primeDef_174 k y = (e : E)⁻¹ • (e • primeDef_174 k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [matrix_linear_eq_lem_9940]
  exact schemes_curves_mem_lem_38 hinv hmem

end Arithmetic2.WittSubspaceNs904
