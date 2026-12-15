import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.CombinatoricsGraphNs1064.Y
open PureShimura.CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
variable {D : PolynomialRingsNs280}

theorem matrix_linear_eq_lem_10600 (a : D.MatrixLinearNs1498) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : IsPolynomialRingsEqPred490 D.n ℝ} (hx : x ∈ D.X) {g g' : CoreArithmeticNs1920 D.n ℝ} (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730 D g)
    (ra' : CoreArithmeticNs1730 D g') (e : g' * g = 1) (ht : D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, IsTensorLiouvilleMemPred2 D (D.e2 (ζ • mvpoly_poly_eq_lem_10 (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have artinGaloisDef_260 := core_arithmetic_mem_lem_478
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : IsTensorLiouvilleMemPred2 D (D.e2 (a.sumDef_266 (Pi.single j ζ)) * D.e2 (a.sumDef_266 fun j => I * t j)) x p := by
    rw [← (artinGaloisDef_260 D).2.1]; exact hp
  have hp2 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 hx (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) ht (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _)).2 hp1
  have hp3 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1) (combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 mvpoly_poly_coeff_le_lem_62) (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _)).1 hp2
  have h_le_hyp_6776 := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 mvpoly_poly_coeff_le_lem_62 (N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 (combinatorics_graph_eq_zero_lem_30 artinGaloisDef_260 a _) (det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1)) hp3 (det_eq_lem_268 ra'.1)).1 (combinatorics_graph_eq_lem_684 ra' hp3.1)
  have matrix_linear_mem_lem_1776 : a.sumDef_266 (Pi.single j ζ) = ζ • mvpoly_poly_eq_lem_10 fun i => (a.N j i : ℝ) := by
    rw [PolynomialRingsNs280.MatrixLinearNs1498.sumDef_266, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_1158, ← mulVec_smul, ← matrix_linear_mem_lem_1776, combinatorics_graph_eq_lem_3176 (det_eq_lem_268 ra'.1) (matrix_eq_lem_1016 e)]
  exact h_le_hyp_6776

end PureShimura.Z.PolynomialRingsNs1000
