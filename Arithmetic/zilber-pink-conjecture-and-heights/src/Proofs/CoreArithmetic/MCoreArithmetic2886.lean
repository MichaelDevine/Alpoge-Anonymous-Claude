import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CoreArithmetic.MCoreArithmeticExists
import Proofs.ArtinGalois.XMatrixLinearPred94
import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.CoreArithmetic.ConvexMeasureNs1604CoreArithmeticEq
import Proofs.CoreArithmetic.KSumEq62

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 Matrix
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem core_arithmetic_prop_lem_2886 (h : X.MatrixLinearNs2598 F S) : MatrixLinearNs2598 F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (combinatorics_graph_le_of_abs_lem_20 z))
theorem core_arithmetic_eq_lem_17316 (g : PolynomialRingsNs712 F) (h : IsDiscrPrimeValExistsPred F S) : X.IsDiscrPrimeValExistsPred F S := fun D R s IsCoreArithmeticExistsPred526 =>
  let ⟨c, l, h⟩ := h D R s IsCoreArithmeticExistsPred526; ⟨c, l, D.n, s.2.1.1.trans (g.polynomial_rings_eq_lem R), h⟩
theorem abs_sum_mem_lem_6 (norm_sum_eq_lem_28 : PolynomialRingsNs1402.CoreArithmeticNs1860 (A 20)) (g : PolynomialRingsNs712 F) (polynomial_rings_eq_lem_2330 : IsValExistsPred30 F) (hk : IsMatrixLinearEqPred678 F S) : IsMatrixLinearExistsPred296 (IsCombinatoricsGraphLePred60 F) S := fun D C M T o m R z => by
  have := g.complex_analytic_eq_lem_4 z.sd.1
  obtain ⟨c, cm⟩ := (polynomial_rings_eq_lem_2330 D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := norm_sum_eq_lem_28 D _ c (matrix_linear_le_lem_2262 z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (ConvexMeasureNs1604.core_arithmetic_exists_lem_762 a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.sum_eq_lem_2258.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (matrix_le_lem_198 cm.2)
  rw [ConvexMeasureNs1604.matrix_linear_ne_zero_lem_240] at e
  subst e
  exact ⟨(matrix_linear_le_lem_2262 z.sd).2.1.1, z.mvpoly_poly_eq_lem_12.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.sum_eq_lem_2258.up (combinatorics_graph_le_lem_3198 q (K.core_arithmetic_le_lem_2526 g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end PureShimuraBounds.M
