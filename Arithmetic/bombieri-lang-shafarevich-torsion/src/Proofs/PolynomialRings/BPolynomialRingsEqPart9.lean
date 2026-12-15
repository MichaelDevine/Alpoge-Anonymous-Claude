import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.ArtinGaloisNs2428MvpolyPolyNe
import Proofs.ArtinGalois.ArtinGaloisHNsHMatrixLinearLe
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial
theorem polynomial_rings_eq_lem_7430 : MvpolyPolyFinPlaceStruct6 := by
  refine ⟨fun K _ _ p τ z h => ?_, fun F _ _ w b h => (mul_le_mul_of_nonneg_right (PolynomialRingsNs.witt_subspace_le_of_fin_place_lem_28 w h) (Nat.cast_nonneg _)).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans (PolynomialRingsNs.prime_spectrum_fin_place_ideal_le_lem_2 w)).ne')⟩
  obtain ⟨a, b, n, rfl⟩ := ArtinGaloisNs2428.mvpoly_poly_ne_zero_lem_320 h
  obtain ⟨c, hc⟩ := ProjectiveVarieties.ArtinGaloisHNs.matrix_linear_eq_of_mvpoly_poly_lem_12 (map (algebraMap ℤ ℚ) a)
  obtain ⟨c', hc'⟩ := ProjectiveVarieties.ArtinGaloisHNs.matrix_linear_eq_of_mvpoly_poly_lem_12 (map (algebraMap ℤ ℚ) b)
  have z : ∀ f : MvPolynomial (Fin p) ℤ, pderiv none (rename some f) = 0 := fun f => pderiv_eq_zero_of_notMem_vars fun m => by simpa using mem_vars_rename _ _ m
  have d : pderiv none (rename some b * X none - rename some a) = rename some b := by simp [z]
  refine ⟨rename some b * X none - rename some a, c + c', ?_, by rwa [d, aeval_rename], fun F _ _ y e m => ?_⟩
  · rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
    exact sub_eq_zero.2 (mul_div_cancel₀ _ n)
  · rw [d, aeval_rename] at m
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm, ← eq_div_iff m] at e
    have h1 := hc F (y ∘ some)
    have h2 := hc' F (y ∘ some)
    rw [aeval_map_algebraMap] at h1 h2
    rw [e, Nat.cast_add, add_mul]
    exact (ProjectiveVarieties.ArtinGaloisHNs.log_height_le_lem_26 _ _).trans (add_le_add h1 h2)
theorem polynomial_rings_eq_lem_6092 : PolynomialRingsStruct298 → MvpolyPolyFinPlaceStruct6 := fun _ => polynomial_rings_eq_lem_7430

end ProjectiveVarieties.B
