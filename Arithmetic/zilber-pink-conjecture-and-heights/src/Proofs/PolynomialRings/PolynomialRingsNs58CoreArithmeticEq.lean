import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEqPart3
import Proofs.AbelianHeights.PolynomialRingsNs58IdealAbsExists
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.PolynomialRingsNs58
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5026 matrix_linear_prop_of_surj_lem_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem core_arithmetic_eq_lem_226 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (go : IsWittSubspaceEqPred1046) (al : IsMvpolyPolyFinrankLePred10 6) (mu' : IsMatrixMemPred8 6)
    (z : IsWittSubspaceEqPred242) : IsMvpolyPolyAbsExistsPred16 ∧ IsMvpolyPolyIffPred14 :=
  have sp : InjStruct50 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨polynomial_rings_eq_lem_892 G l k b matrixDef_896 go sp z, core_arithmetic_eq_lem_2380 G l k b matrixDef_896 go sp mu' z⟩
end OptimalSubvarieties.PolynomialRingsNs58
