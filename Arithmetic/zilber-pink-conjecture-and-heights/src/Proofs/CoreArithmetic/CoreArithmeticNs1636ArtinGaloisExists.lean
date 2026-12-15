import Proofs.ComplexAnalytic.PolynomialRingsNs120CombinatoricsGraphNs978
import Proofs.ComplexAnalytic.CoreArithmeticNs1636CoreArithmeticNs86
set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1636

theorem artin_galois_exists_lem_670 : CoreArithmeticNs1770 := fun _ L f B hf hb => mvpoly_poly_le_of_analytic_norm_lem_2 L f B hf hb

theorem mvpoly_poly_eq_lem : IsMatrixLinearNeZeroPred4 := fun n K => by
  obtain ⟨m0, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := polynomial_rings_le_lem_48 n K
  obtain ⟨p, h1, h2, h3⟩ := inf_place_exists_lem n K (val_iff_lem_8 m0) m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (absDef_436 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact abelian_heights_le_lem_14 (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1636
