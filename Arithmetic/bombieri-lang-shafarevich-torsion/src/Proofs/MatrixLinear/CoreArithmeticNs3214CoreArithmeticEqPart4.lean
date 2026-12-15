import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22
import Proofs.CoreArithmetic.CoreArithmeticNs100CoreArithmeticLe
set_option autoImplicit false

namespace ProjectiveVarieties.CoreArithmeticNs3214
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_21778 : TensorLiouvilleStruct28 → IsMatrixBijNormLePred → IsSubmoduleMatrixNormLePred := by
  intro pl polynomial_rings_eq_lem_1228 n r p N T Y matrixLinearDef_1292 hN wt on sp
  obtain ⟨norm_exists_lem_166, v⟩ := polynomial_rings_eq_lem_1228 r
  have deriv_norm_integral_le_lem : ∀ X : Matrix (Fin r) (Fin r) ℂ, ‖suppCoeffDef X‖ ^ 2 = (trace (Xᴴ * X)).re := fun X => by
    rw [← (v X X).1]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (suppCoeffDef X)).symm
  obtain ⟨-, p2, core_arithmetic_ne_zero_lem_70, -⟩ := pl (Matrix (Fin r) (Fin r) ℂ) n N
  obtain ⟨witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := core_arithmetic_ne_zero_lem_70 matrixLinearDef_1292
  have he : ∀ k, (card_abs_prod_le_lem n k N)ᴴ = card_abs_prod_le_lem n k N := (p2 (fun x x' => xᴴ = x') N conjTranspose_one hN (by
    rintro x _ y _ rfl rfl
    exact ⟨conjTranspose_add x y, conjTranspose_mul x y⟩) (by
    rintro c x _ rfl
    exact (conjTranspose_smul (c : ℂ) x).trans (congrArg (· • xᴴ) (Complex.conj_ofReal c)))).1
  have mvpoly_poly_eq_lem_1986 : ‖suppCoeffDef N‖ ^ 2 ≤ (n : ℝ) ^ 2 * r := by
    rw [deriv_norm_integral_le_lem, hN]
    refine CoreArithmeticNs100.absDef_510 (P := fun k => card_abs_prod_le_lem n k N) core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 fun k => (sq_nonneg ‖suppCoeffDef (card_abs_prod_le_lem n k N)‖).trans_eq ?_
    rw [deriv_norm_integral_le_lem, he, witt_subspace_eq_lem_336, if_pos rfl]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 sp
  have e : ∑ a, c a • Y a = T := norm_exists_lem_166.1 (by simpa only [map_sum, map_smul] using hc)
  have e2 : suppCoeffDef (Tᴴ * T - T * Tᴴ) = ∑ a, c a • suppCoeffDef (Tᴴ * Y a - Y a * Tᴴ) := by
    have h := CoreArithmeticNs100.polynomialRingsDef_124 Tᴴ c Y
    rw [e] at h
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  have polynomial_rings_eq_lem_4406 := CoreArithmeticNs100.core_arithmetic_le_lem on (fun a => suppCoeffDef (Tᴴ * Y a - Y a * Tᴴ)) c
  rw [hc, ← e2] at polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : 2 * ‖suppCoeffDef T‖ ^ 2 ≤ ‖suppCoeffDef N‖ * ‖suppCoeffDef (Tᴴ * T - T * Tᴴ)‖ := by
    refine le_trans (le_of_eq ?_) (re_inner_le_norm (𝕜 := ℂ) _ _)
    rw [(v _ _).1, hN, CoreArithmeticNs100.mvpoly_poly_tot_deg_le_lem_20 wt, deriv_norm_integral_le_lem]
    simp
  exact CoreArithmeticNs100.abelian_heights_le_lem_14 (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _) polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406

end ProjectiveVarieties.CoreArithmeticNs3214
