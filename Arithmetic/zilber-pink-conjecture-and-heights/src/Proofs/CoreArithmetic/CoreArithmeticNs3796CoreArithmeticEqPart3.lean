import Proofs.CoreArithmetic.CoreArithmeticNs3796CoreArithmeticLt
import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678

set_option autoImplicit false
namespace CoreArithmeticNs3796
open PureShimura

def IsCoreArithmeticEqPred792 : Prop := ∀ S, IsPolynomialRingsEqPred S → ComplexAnalyticNs108 S
def PolynomialRingsNs120 : Prop := ∀ _ : ∀ S, IsPolynomialRingsEqPred S, ZilberPink
theorem core_arithmetic_prop_lem_2528 (ht : H.IsArtinGaloisEqPred492) (sz : ∀ S, H.IsLogHeightDiscrFinrankExistsPred30 S) (sum_mem_of_ideal_lem_10 : H.IsPolynomialRingsEqPred322) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_ne_zero_lem_412 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (cls : H.IsFinrankPrimeValExistsPred) (s1 : H.MatrixLinearNs812 true)
    (s2 : H.MatrixLinearNs812 false) (matrix_linear_le_lem_378 : H.IsPolynomialRingsEqPred312) (val_lt_lem_128 : IsFinrankExistsPred106) (mkPlacedTensor : IsMatrixLinearEqPred1402) (matrix_linear_le_lem_2338 : ∀ S, H.IsFinrankSubmoduleAbsExistsPred S) : IsCoreArithmeticEqPred792 :=
  MatrixLinearNs1216.matrix_linear_prop_lem_1010 ht sz sum_mem_of_ideal_lem_10 core_arithmetic_le_lem_6338 matrix_linear_ne_zero_lem_412 cls s1 s2 matrix_linear_le_lem_378 val_lt_lem_128 mkPlacedTensor matrix_linear_le_lem_2338
theorem lin_indep_iff_of_mvpoly_poly_lem (g : PolynomialRingsStruct232) (s : IsCoreArithmeticLtPred76) (h : IsCoreArithmeticEqPred792) : PolynomialRingsNs120 := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end CoreArithmeticNs3796
