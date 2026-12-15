import Proofs.MatrixLinear.MatrixLinearNs2048MatrixLinearEqPart4
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix

theorem core_arithmetic_eq_lem_10828 : MatrixLinearNs2048.IsMatrixLinearExistsPred216 := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.submoduleZmodDef_2
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.matrixDef_8
  refine MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem combinatorics_graph_eq_zero_of_sum_lem_20 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hB : MatrixLinearNs1452.IsFinrankExistsPred134) (h_subset_hyp_210 : MatrixLinearNs1452.IsCardExistsPred128) (hA : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (hI : MatrixLinearNs1452.IsMatrixLinearExistsPred482) : MatrixLinearNs2048.IsMvpolyPolyExistsPred322 := MatrixLinearNs2048.matrix_linear_prop_lem_2478 hR hB h_subset_hyp_210 hA hI core_arithmetic_eq_lem_10828

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
