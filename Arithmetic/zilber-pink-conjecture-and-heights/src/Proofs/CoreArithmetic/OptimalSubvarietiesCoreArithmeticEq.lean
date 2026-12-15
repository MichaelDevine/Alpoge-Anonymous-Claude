import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEqPart5
import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRingsLt
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearExists
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearEqPart6

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem core_arithmetic_eq_lem_24200 (h5 : IsMatrixLinearIffPred6) (h_eq_hyp_32 : IsMatrixLinearIffPred28) : IsFinrankLePred76 := artin_galois_eq_lem_9284 h5 h_eq_hyp_32
theorem core_arithmetic_eq_lem_5346 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (a : CoreArithmeticNs1604) (p : IsMatrixLinearExistsPred488) (s : IsAnalyticMatrixDerivExistsPred) : IsDisjointCardExistsPred :=
  core_arithmetic_eq_lem_3566 G l k b a.val_fld_422 p (convex_measure_eq_lem_128 G l k b s)
theorem core_arithmetic_prop_lem_264 : (IsMatrixLinearIffPred6 → IsMatrixLinearIffPred28 → IsFinrankLePred76) ∧ (coefficientNorm → IsMatrixLinearIffPred110 → IsMatrixLinearIffPred138 → IsMatrixLinearIffPred6 → IsMatrixLePred6 → SL → MatrixLinearStruct122) ∧
    ∀ (_ : PolynomialRingsStruct232) (_ : coreArithmeticDef_1042) (_ : CoreArithmeticStruct312) (_ : IsFinrankExistsPred178), IsMatrixLinearExistsPred488 ∧ ArtinGaloisStruct224 ∧ IsMatrixLinearEqPred322 ∧ (CoreArithmeticNs1604 → IsAnalyticMatrixDerivExistsPred → IsDisjointCardExistsPred ∧ (IsAbsExistsPred366 → ComplexAnalyticStruct)) :=
  ⟨artin_galois_eq_lem_9284, polynomial_rings_lt_lem_146, fun G l k b => ⟨tensor_liouville_eq_lem_698 G k b, matrix_linear_eq_lem_12486 G l k b, tensor_liouville_eq_lem_862 G l b (tensor_liouville_eq_lem_698 G k b) (matrix_linear_eq_lem_12486 G l k b),
    fun a s => ⟨core_arithmetic_eq_lem_5346 G l k b a (tensor_liouville_eq_lem_698 G k b) s, polynomial_rings_eq_of_mvpoly_poly_lem_692 G l k b (tensor_liouville_eq_lem_698 G k b) (core_arithmetic_eq_lem_5346 G l k b a (tensor_liouville_eq_lem_698 G k b) s)⟩⟩⟩
end OptimalSubvarieties
