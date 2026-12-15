import Proofs.ConvexMeasure.CoreArithmeticNs3214Size

open MvPolynomial

namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace MatrixLinearNs2
theorem witt_subspace_mem_of_witt_lem {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) (i : Fin n) :
    ∃ N : ℕ, (X i : MvPolynomial (Fin n) ℂ) ^ N ∈ Ideal.span (Set.range G) :=
  (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span (Set.range G))).le fun x m => by
    rw [aeval_X, h x fun j => m _ (Ideal.subset_span ⟨j, rfl⟩), Pi.zero_apply]
theorem matrix_linear_eq_zero_of_det_lem {n : ℕ} {G : Fin n → MvPolynomial (Fin n) ℂ} (h : ∀ x : Fin n → ℂ, (∀ i, eval x (G i) = 0) → x = 0) {k : Type} [Field k]
    (f : MvPolynomial (Fin n) ℂ →+* k) (z : ∀ i, f (G i) = 0) (i : Fin n) : f (X i) = 0 := by
  obtain ⟨N, m⟩ := witt_subspace_mem_of_witt_lem h i
  exact pow_eq_zero_iff'.1 ((map_pow f _ N).symm.trans ((Ideal.span_le.2 (Set.range_subset_iff.2 z) : _ ≤ RingHom.ker f) m)) |>.1
theorem deriv_eq_zero_of_mvpoly_poly_lem {n d : ℕ} {F : MvPolynomial (Fin n) ℂ} (d1 : 1 ≤ d) (h : F.IsHomogeneous d) {x : Fin n → ℂ} (z : ∀ i, eval x (pderiv i F) = 0) : eval x F = 0 := by
  have e := congrArg (eval x) h.sum_X_mul_pderiv
  simp only [map_sum, map_mul, z, mul_zero, Finset.sum_const_zero, map_nsmul, nsmul_eq_mul, map_natCast] at e
  exact (mul_eq_zero.1 e.symm).resolve_left (Nat.cast_ne_zero.2 (by omega))
end MatrixLinearNs2

theorem core_arithmetic_eq_lem_9612 : IsArtinGaloisIffPred110 := fun _ _ _ d1 h => ⟨⟨fun s x z => s ℂ (RingHom.id ℂ) x (MatrixLinearNs2.deriv_eq_zero_of_mvpoly_poly_lem d1 h z) z, fun s _ _ φ x _ z =>
  _root_.funext fun i => (eval₂_X φ x i).symm.trans (MatrixLinearNs2.matrix_linear_eq_zero_of_det_lem s (eval₂Hom φ x) z i)⟩, MatrixLinearNs2.witt_subspace_mem_of_witt_lem⟩

end SmoothHypersurfaces.CoreArithmeticNs3214
