import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.CombinatoricsGraph.PolynomialRingsNs1498Low
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1498
open Matrix Filter Topology Metric PureShimura.H
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730)

theorem core_arithmetic_lt_lem_636 {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < normSumProdDef D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem idealSubmoduleDef (dep : IsIdealTotDegLtPred) (det_norm_eq_lem_14 : complexAnalyticDef_108) : IsComplexAnalyticEqPred252 := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, det_norm_eq_lem_14⟩ := det_norm_eq_lem_14 D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, matrix_linear_eq_lem_8048⟩ := combinatorics_graph_eq_lem_4544 i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bij_subset_lem d.1).1.1),
    L.submodule_abs_mem_lem_16 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := det_norm_eq_lem_14 _ _ (PolynomialRingsNs1000.det_eq_lem_216 mvpoly_poly_tot_deg_exists_lem_18 ht) rfl
  have E := core_arithmetic_lt_lem_636 b (mvpoly_poly_tot_deg_exists_lem_18.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736
  refine ⟨α, i₀, d, p2, fun s A v w x hA core_arithmetic_eq_lem_15176 e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (matrix_linear_eq_lem_8048 s A w v _ 3 x hA core_arithmetic_eq_lem_15176 (by positivity) p1 (by norm_num)
    x1).2 _ core_arithmetic_ne_zero_lem_70 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (matrix_linear_le_lem_512 u z).trans' (norm_le_pi_norm _ (I j))) core_arithmetic_iff_lem_736
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, matrix_linear_eq_lem_120]
  congr 2
  field_simp

end PureShimura.Z.PolynomialRingsNs1498
