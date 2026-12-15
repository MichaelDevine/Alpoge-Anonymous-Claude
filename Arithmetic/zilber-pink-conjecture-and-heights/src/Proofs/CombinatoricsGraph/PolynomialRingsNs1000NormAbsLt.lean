import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.CombinatoricsGraph.YMvpolyPolySupp
import Proofs.MatrixLinear.PContEq186
import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs2508CoreArithmeticEq
import Proofs.CoreArithmetic.LPolyCoeffNat
import Proofs.CoreArithmetic.LCoreArithmeticEqPart4
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open Matrix Complex Filter Topology Metric PureShimura.L
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open NormedSpace (exp)
variable {D : PolynomialRingsNs280} {g g' : CoreArithmeticNs1920 D.n ℝ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsNormAbsLtPred : N.IsAbsExistsPred366 := N.CoreArithmeticNs2508.abelian_heights_le_lem_94 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478
theorem matrix_eq_lem_2484 (g g' : CoreArithmeticNs1920 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem matrix_eq_lem_1016 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← matrix_eq_lem_2484, e]; exact Matrix.map_one _ ofReal_zero ofReal_one
theorem det_eq_lem_268 (a : MatrixLinearNs34 D g) : MatrixLinearNs34 D (g.map ofReal) := by
  refine ⟨isUnit_det_of_right_inverse (matrix_eq_lem_1016 (mul_nonsing_inv g a.1)), fun x => ?_⟩
  have h1 : ∀ v, g.map ofReal * ad D.L ℂ (mvpoly_poly_eq_lem_10 v) = ad D.L ℂ (g.map ofReal *ᵥ mvpoly_poly_eq_lem_10 v) * g.map ofReal := fun v => by
    rw [← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400, ← matrix_eq_lem_2484, ← matrix_eq_lem_2484, a.2]
  rw [show x = mvpoly_poly_eq_lem_10 (fun i => (x i).re) + I • mvpoly_poly_eq_lem_10 fun i => (x i).im from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]]
  simp only [mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1]
theorem combinatorics_graph_eq_lem_684 (a : CoreArithmeticNs1730 D g) (hy : y ∈ D.X) : IsTensorLiouvilleMemPred2 D (g.map ofReal) y (g *ᵥ y) :=
  ⟨a.2 y hy, by rw [matrix_linear_eq_of_matrix_lem_1158, sub_self, mulVec_zero]⟩
theorem det_eq_lem_216 (h : CoreArithmeticNs1730 D g) (h' : CoreArithmeticNs1730 D g') : CoreArithmeticNs1730 D (g * g') :=
  ⟨N.CoreArithmeticNs322.matrix_linear_eq_lem_2506 h.1 h'.1, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem combinatorics_graph_exists_lem_284 (hy : y ∈ D.X) : ∃ g g', CoreArithmeticNs1730 D g ∧ CoreArithmeticNs1730 D g' ∧ g * g' = 1 ∧ g *ᵥ D.y₀ = y := by
  obtain ⟨Y, -, -, e⟩ := (matrix_linear_eq_lem_10916 _ D.L _ D.mem).2.2.2.2.2.1 y hy
  exact ⟨_, _, det_mem_lem_16 D Y, det_mem_lem_16 D (-Y), by rw [matrix_linear_eq_lem_11984]; exact core_arithmetic_eq_lem_19690 _, e.symm⟩
theorem det_eq_lem_310 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ) :=
  ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩
theorem combinatorics_graph_eq_lem_176 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : CoreArithmeticNs1730 D (artinGaloisDef_1108 ℝ γ⁻¹) :=
  inv_eq_right_inv (matrix_linear_eq_lem_8980 (R := ℝ) γ).1 ▸ CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_916 (det_eq_lem_310 h)
theorem combinatorics_graph_eq_lem_3176 {G G' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs34 D G) (e : G * G' = 1) (Z : IsPolynomialRingsEqPred490 D.n ℂ) : D.e2 (G *ᵥ Z) = G * (D.e2 Z * G') := by
  have e' := mul_eq_one_comm.1 e
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, MatrixLinearNs2814.matrix_linear_eq_lem_11628 a.2 e]
  simp only [sq, mul_add, add_mul, one_mul, e, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc G' G, e', one_mul]
theorem matrix_card_abs_le_lem_10 {n : ℕ} {M : CoreArithmeticNs1920 n ℝ} {K : ℝ} (h : ∀ i j, |M i j| ≤ K) (v : IsPolynomialRingsEqPred490 n ℝ) (i : Fin n) : |(M *ᵥ v) i| ≤ n * (K * ‖v‖) := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => |M i k * v k|) (K * ‖v‖) fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (h i k) (norm_le_pi_norm v k) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact (Finset.abs_sum_le_sum_abs (fun k => M i k * v k) Finset.univ).trans this
theorem combinatorics_graph_eq_lem_78 {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {M : ℕ} (hb : D.Base M θ 𝒯) (hy : y ∈ D.X)
    {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : H.normSumProdDef D θ 𝒯 (arithmeticAction γ y) = H.normSumProdDef D θ 𝒯 y := by
  obtain ⟨s, s0, e⟩ := (hb.sep y hy _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 h) hy)).2 ⟨γ, h, rfl⟩
  simp only [H.normSumProdDef, e, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]

end PureShimura.Z.PolynomialRingsNs1000
