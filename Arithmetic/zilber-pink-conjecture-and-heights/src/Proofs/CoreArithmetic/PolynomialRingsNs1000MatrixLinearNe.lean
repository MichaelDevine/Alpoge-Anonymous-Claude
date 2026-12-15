import Proofs.CoreArithmetic.PolynomialRingsNs1000ConvexMeasure116
import Proofs.CoreArithmetic.PolynomialRingsNs1000CoreArithmeticEq
import Proofs.CoreArithmetic.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
variable {D : PolynomialRingsNs280}

theorem matrix_linear_ne_zero_lem_22 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) : IsCoreArithmeticLtPred76 := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ := norm_eq_zero_lem_24 (D := D)
  obtain ⟨B, constantZero, hB⟩ := norm_le_lem_926 a
  have IsCoreArithmeticLtPred24 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (IsCoreArithmeticLtPred24 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have core_arithmetic_le_lem_1694 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) core_arithmetic_le_lem_1694) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', mvpoly_poly_tot_deg_exists_lem_18, ra', e, hg⟩ := combinatorics_graph_exists_lem_284 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [MatrixLinearNs2814.matrix_linear_eq_lem_11628 ra'.1.2 e']
    exact core_arithmetic_eq_zero_lem_426 e (by rw [CombinatoricsGraphNs1064.Y.matrix_eq_lem_2770, ← map_pow, pow_three', (a.polynomialRingsDef_124 j j j).2, map_zero])
  have h_step_hyp_19020 : ad D.L ℂ (mvpoly_poly_eq_lem_10 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [matrix_eq_lem_400]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (derivDef_12 IsCoreArithmeticLtPred24 h_step_hyp_19020 z (matrix_linear_eq_lem_10600 a t0 (a.matrix_linear_exists_lem_198.2 hx) mvpoly_poly_tot_deg_exists_lem_18 ra' e' (by rw [hg]; exact ht) j)) PolynomialRingsNs1206.le)
  obtain ⟨i, hi⟩ := matrix_linear_exists_lem_184 γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (det_eq_lem_216 (combinatorics_graph_eq_lem_176 hγ) mvpoly_poly_tot_deg_exists_lem_18) i j).1
  have e1 : (artinGaloisDef_1108 ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
  rw [e1] at r
  have k := matrix_card_abs_le_lem_10 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have linear_recurrence_eq_lem_500 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at linear_recurrence_eq_lem_500
  linarith

end PureShimura.Z.PolynomialRingsNs1000
