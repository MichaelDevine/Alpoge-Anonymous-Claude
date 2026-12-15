import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.MatrixLinear.WBox
import Proofs.CoreArithmetic.CoreArithmeticNs3826Iff104
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs3826.W
open UniformPoints2.W UniformBounds

theorem core_arithmetic_eq_lem_9630 (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.W.IsPolynomialRingsLePred66 := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => AbelianHeightsNs314.mono (j := 5) (.mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.computable_eq_lem_30 (.pow (.mul .coreArithmeticDef_56 (.computable_eq_lem_30 .coreArithmeticDef_56)) .coreArithmeticDef_56))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ x top hs l u ⟨_, u0, tac_step_4, convex_measure_eq_lem_7024⟩ t _ w hw dep
  obtain ⟨A, PolynomialRingsNs498, d, e⟩ := matrix_linear_prop_of_matrix_lem (n := Fintype.card σ) (s := s) x top (by rw [← polynomial_rings_iff_lem_218.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b matrix_linear_eq_lem_4104 =>
    ⟨CombinatoricsGraphNs470 D (l * b), u ^ b, pow_ne_zero _ u0, (matrix_linear_eq_lem_10882 k K fg σ z D polynomial_rings_iff_lem_218 _).1, convex_measure_eq_lem_7024 b matrix_linear_eq_lem_4104, fun τ _ y a hy ha => submodule_iff_lem_30.2 fun O hO => by
      have mvpoly_poly_eq_lem_1986 := (UniformPoints2.CoreArithmeticNs3826.val_iff_lem_104 (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((tac_step_4 O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le mvpoly_poly_eq_lem_1986.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (UniformPoints2.CoreArithmeticNs3826.val_le_of_submodule_lem_6 O hO.2 mvpoly_poly_eq_lem_1986.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ mvpoly_poly_eq_lem_1986.1 ha⟩) w hw dep
  refine ⟨A, PolynomialRingsNs498, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end UniformPoints2.CoreArithmeticNs3826.W
