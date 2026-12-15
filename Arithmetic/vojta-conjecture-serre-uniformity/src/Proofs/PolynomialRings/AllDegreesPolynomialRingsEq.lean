import Proofs.PolynomialRings.AllDegreesIdealNormIdeal
import Proofs.PolynomialRings.PolynomialRingsNs400TotDegExists
import Proofs.WittSubspace.AllDegreesFormHelpersPolynomialRingsLe
import Proofs.AbelianHeights.AllDegreesFormFinrankLe206
import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank

namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField AllDegreesForm MvPolynomial

theorem polynomial_rings_eq_lem_4484 : PolynomialRingsNs400 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := witt_subspace_eq_lem_2962 K _ G.support fun mvpolyPolyDef_182 => G.coeff mvpolyPolyDef_182
  have h_ne_zero_hyp_280 : 0 ≤ H := (D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem _).trans (hH 0)
  have hf : 1 ≤ finrankLogDef_14 K := finrank_le_lem_206
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ mvpolyPolyDef_182 ∈ G.support, AbcStatement.ht (G.coeff mvpolyPolyDef_182) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun mvpolyPolyDef_182 _ => hH mvpolyPolyDef_182).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast IntegralPoints.PolynomialRingsNs400.card_supp_le_of_mvpoly_poly_lem_40 G hδ) h_ne_zero_hyp_280
  have matrix_linear_eq_lem_10524 : ∀ mvpolyPolyDef_182, (∑ n ∈ G.support, monomial n (z n)).coeff mvpolyPolyDef_182 = if mvpolyPolyDef_182 ∈ G.support then z mvpolyPolyDef_182 else 0 := fun mvpolyPolyDef_182 => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine IntegralPoints.PolynomialRingsNs400.matrix_linear_prop_of_matrix_lem δ K i G Ω x y 1 le_rfl (H + finrankLogDef_14 K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun mvpolyPolyDef_182 => ?_) (fun mvpolyPolyDef_182 => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, matrix_linear_eq_lem_10524]
    split_ifs with h
    · exact (hz mvpolyPolyDef_182 h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [matrix_linear_eq_lem_10524, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) h_ne_zero_hyp_280
    split_ifs with h
    · exact (hz mvpolyPolyDef_182 h).2.trans (by linarith)
    · simp only [map_zero, D.ConvexMeasureNs2232.witt_subspace_eq_zero_lem_18, zero_le_one, max_eq_left, Real.log_one]
      linarith

end Arithmetic2.IntegralPoints.AllDegrees
