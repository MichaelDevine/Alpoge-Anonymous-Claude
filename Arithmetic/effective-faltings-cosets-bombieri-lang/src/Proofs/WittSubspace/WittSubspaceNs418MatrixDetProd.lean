module
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs418
open NumberField

theorem matrix_det_prod_eq_lem_54 {K : Type} [Field K] [CharZero K] {d p m : ℕ} (deriv_sum_eq_of_coeff_lem : Fin d → Derivation ℚ K K)
    (h : Fin p → Derivation ℚ K K → K) (c : K) (A : Fin p → Fin m → K) (ℓ : Fin m → K)
    (hh : ∀ i D, h i D = c * ∑ l, A i l * (D (ℓ l) / ℓ l)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => h (J i) (deriv_sum_eq_of_coeff_lem t)).det = c ^ d * ∑ τ : Fin d → Fin m,
      (∏ i, A (J i) (τ i)) * (Matrix.of fun i t => deriv_sum_eq_of_coeff_lem t (ℓ (τ i)) / ℓ (τ i)).det := by
  classical
  have artin_galois_le_lem_3434 : (fun i t => h (J i) (deriv_sum_eq_of_coeff_lem t)) = fun i => c • ∑ l, A (J i) l • fun t => deriv_sum_eq_of_coeff_lem t (ℓ l) / ℓ l := by
    funext i t
    simp [hh, Finset.sum_apply]
  change (Matrix.detRowAlternating (n := Fin d) (R := K)).toMultilinearMap (fun i t => h (J i) (deriv_sum_eq_of_coeff_lem t)) = _
  rw [artin_galois_le_lem_3434, MultilinearMap.map_smul_univ, MultilinearMap.map_sum, smul_eq_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem card_exists_of_log_height_lem {F : Type} [Field F] [NumberField F] (s : Finset F) :
    ∃ D : ℕ, 0 < D ∧ ∀ (w : FinitePlace F), ∀ x ∈ s, w ((D : F) * x) ≤ 1 := by
  classical
  choose e he hi using fun x : F => log_height_log_le_lem_16 x
  refine ⟨∏ x ∈ s, e x, Finset.prod_pos fun x _ => he x, fun w x hx => ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem e hx
  rw [hq, Nat.cast_mul, mul_comm (e x : F), mul_assoc, map_mul]
  refine mul_le_one₀ ?_ (apply_nonneg _ _) (witt_subspace_le_of_fin_place_lem_64 w (hi x))
  exact witt_subspace_le_of_fin_place_lem_64 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (q : ℤ)))

end Corollaries.LogCotangent.WittSubspaceNs418
