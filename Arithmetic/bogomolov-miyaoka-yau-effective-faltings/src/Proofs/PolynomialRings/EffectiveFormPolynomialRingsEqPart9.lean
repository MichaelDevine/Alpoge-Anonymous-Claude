import Proofs.MatrixLinear.PolynomialRingsBoundsNsCardSumMem
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial PolynomialRingsBoundsNs

theorem polynomial_rings_eq_lem_5098 : IsArtinGaloisEqPred644 := by
  intro T D
  have MatrixLinearStruct158 := T.bounded
  exact {
    graph := polynomial_rings_prop_lem_1388 D
    eq := polynomial_rings_eq_lem_3540 D
    ne := fun h h' => D.not (polynomial_rings_eq_lem_3540 D h h')
    zero := polynomial_rings_eq_lem_1756 MatrixLinearStruct158 D
    one := polynomial_rings_eq_lem_182 MatrixLinearStruct158 D
    nat := polynomial_rings_eq_lem_5414 MatrixLinearStruct158 D
    int := polynomial_rings_eq_lem_150 MatrixLinearStruct158 D
    add := polynomial_rings_eq_lem_1188 MatrixLinearStruct158 D
    sub := polynomial_rings_eq_lem_4860 MatrixLinearStruct158 D
    neg := polynomial_rings_eq_lem_5978 MatrixLinearStruct158 D
    mul := polynomial_rings_eq_lem_2626 MatrixLinearStruct158 D
    inv := polynomial_rings_eq_lem_6762 MatrixLinearStruct158 D
    div := polynomial_rings_eq_lem_1600 MatrixLinearStruct158 D
    pow := polynomial_rings_eq_lem_6044 MatrixLinearStruct158 D
    ite := polynomial_rings_eq_lem_436 D
    sum := sum_mem_of_card_lem_12 MatrixLinearStruct158 D
    prod := prod_mem_of_card_lem_16 MatrixLinearStruct158 D
    det := det_eq_of_matrix_lem_188 MatrixLinearStruct158 D
    aeval := polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D
    elim := polynomial_rings_eq_lem_1770
    indep := lin_indep_eq_lem_78 MatrixLinearStruct158 D }

end Arithmetic2.EffectiveForm
