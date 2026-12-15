import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq

set_option autoImplicit false
namespace PureShimuraBounds.M
open PureShimura
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R)
include g s
theorem combinatorics_graph_eq_lem_4186 (i j) : PolynomialRingsNs410 (F R) (matrix_linear_mem_lem_2370 D.L ℂ i j) := by
  have := g.complex_analytic_eq_lem_4 s.1
  have r : (D.n : ℤ) ≤ R := Int.ofNat_le.2 s.2.1.1
  have a : ∀ (f : Fin D.n → ℤ) (b : ℤ), 0 ≤ b → (∀ x, |f x| ≤ b) → |∑ x, f x| ≤ R * b := fun f b p h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h x).trans (by
      rw [Finset.card_fin, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right r p))
  refine PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 ((a _ _ (by positivity) fun x => a _ (R * R) (by positivity) fun y => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 ..) (s.2.1.2 ..) (abs_nonneg _) (by positivity))).trans ?_) (by omega)
  exact_mod_cast (show R * (R * (R * R)) = R ^ 4 by ring).trans_le (g.pow R)
theorem det_le_lem_12 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ F (F R) := by
  have := g.complex_analytic_eq_lem_4 s.1
  have := s.2.1.1
  have := ((PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 _ _ (g.det_eq_of_matrix_lem_126 (combinatorics_graph_eq_lem_4186 g s) (by rw [Fintype.card_fin]; omega))).2.2.2.2.2.2 ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℤ)
    (((Int.castRingHom ℂ).map_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rwa [Rat.num_intCast, ← Int.natCast_natAbs, Nat.cast_le] at this
end PureShimuraBounds.M
