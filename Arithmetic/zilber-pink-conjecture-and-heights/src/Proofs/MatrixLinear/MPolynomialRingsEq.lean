import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1292ArtinGaloisNs3068

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 Matrix
variable {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (sp : MatrixLinearNs1292.IsLinIndepExistsPred20 F) {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {R : ℕ}
theorem polynomial_rings_eq_lem_4800 (h : ExplicitInequalities F S) : combinatoricsGraphDef_78 F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem CoreArithmeticNs1276.matrix_linear_eq_lem_1684 (h : CoreArithmeticNs1276 D c 𝔱 R) : MatrixLinearNs1292.ArtinGaloisNs1806 R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, MatrixLinearNs1292.matrix_linear_iff_lem_164.1 h.2.2.1⟩
theorem lin_indep_eq_lem_48 (matrix_linear_iff_lem_120 : MatrixLinearNs1292.IsNcardAbsLePred14 F) : matrixMatrixDef_282 F := fun D c 𝔱 R h => (matrix_linear_iff_lem_120.1 D c 𝔱 R (h.matrix_linear_eq_lem_1684 sp)).2.2
include g
theorem schemes_curves_prop_of_matrix_lem_2 (h : MatrixLinearNs1292.ArtinGaloisNs1806 R D c 𝔱) : CoreArithmeticNs1276 D c 𝔱 (F R) :=
  ⟨matrix_linear_le_lem_2262 h.1 (g.polynomial_rings_eq_lem R), h.2.1, matrix_le_lem_198 (MatrixLinearNs1292.matrix_linear_iff_lem_164.2 h.2.2.2) (g.polynomial_rings_eq_lem R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem matrix_linear_eq_lem_1906 (convexMeasureDef_652 : MatrixLinearNs1292.IsPolySeparableInjExistsPred F) : IsPolySeparableInjExistsPred F := fun D 𝔱 R o h => (convexMeasureDef_652 D 𝔱 R h.1 (h.matrix_linear_eq_lem_1684 sp).2.2.1 o).imp fun _ k =>
  ⟨o, submodule_le_of_abs_lem h.2.2.2 (g.polynomial_rings_eq_lem R), fun i => MatrixLinearNs1292.matrix_linear_iff_lem_164.2 (k.1 i), fun i j => combinatorics_graph_eq_lem_6302 (k.2 i j)⟩
theorem matrix_linear_eq_lem_1066 (mvpoly_poly_ideal_mem_lem_34 : MatrixLinearNs1292.IsMatrixLinearExistsPred206 F) : IsMatrixLinearExistsPred206 (IsCombinatoricsGraphLePred60 F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, h_step_hyp_8978, φ, z, l, a, b, e, f⟩ := mvpoly_poly_ideal_mem_lem_34 D c 𝔱 U R (h.matrix_linear_eq_lem_1684 sp) r
  ⟨D₁, h_step_hyp_8978, φ, z, l, (schemes_curves_prop_of_matrix_lem_2 g sp ⟨a, l.one.1.1, b, MatrixLinearNs1292.matrix_linear_iff_lem_164.1 a.2.2⟩).up (g.IsMatrixLinearLePred76 2), combinatorics_graph_le_lem_3198 (fun i j => combinatorics_graph_eq_lem_6302 (e i j)) (g.IsMatrixLinearLePred76 1),
    matrix_le_lem_198 (MatrixLinearNs1292.matrix_linear_iff_lem_164.2 f) (g.IsMatrixLinearLePred76 1)⟩
theorem matrix_linear_eq_lem_6976 (tr : MatrixLinearNs1292.IsFinrankNcardAbsLePred8 F) (polynomial_rings_eq_lem_2330 : MatrixLinearNs1292.IsValExistsPred30 F) : IsValExistsPred30 (IsCombinatoricsGraphLePred60 F) := fun D R s => by
  refine ⟨?_, fun k => (polynomial_rings_eq_lem_2330 D R s k).1.imp fun _ h => (schemes_curves_prop_of_matrix_lem_2 g sp h).up (g.IsMatrixLinearLePred76 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.submoduleDef_14 y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, matrix_le_lem_198 (MatrixLinearNs1292.matrix_linear_iff_lem_164.2 e) (g.IsMatrixLinearLePred76 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.matrix_linear_iff_lem_1120.1 (b.ge (le hx')) x (le hx)

end PureShimuraBounds.M
