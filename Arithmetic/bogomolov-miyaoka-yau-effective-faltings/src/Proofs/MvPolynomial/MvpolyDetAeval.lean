import Proofs.MvPolynomial.MvpolyMatrixDet149
noncomputable section
namespace aux_sym_5167.aux_sym_7037
open MvPolynomial AuxNs870

theorem aux_sym_7612 : auxDef_3922 := by
  intro T D
  have aux_sym_4553 := T.bounded
  exact {
    graph := of_complex_lem_631 D
    eq := eq_of_complex_lem_517 D
    ne := fun h h' => D.not (eq_of_complex_lem_517 D h h')
    zero := complex_lem_99 aux_sym_4553 D
    one := complex_lem_11 aux_sym_4553 D
    nat := complex_lem_274 aux_sym_4553 D
    int := complex_lem_7 aux_sym_4553 D
    add := of_complex_lem_150 aux_sym_4553 D
    sub := of_complex_lem_608 aux_sym_4553 D
    neg := of_complex_lem_752 aux_sym_4553 D
    mul := of_complex_lem_317 aux_sym_4553 D
    inv := of_complex_lem_871 aux_sym_4553 D
    div := of_complex_lem_196 aux_sym_4553 D
    pow := of_complex_lem_768 aux_sym_4553 D
    ite := of_complex_lem_54 D
    sum := sum_mem_of_complex_finset_lem_11 aux_sym_4553 D
    prod := prod_mem_of_complex_finset_lem_13 aux_sym_4553 D
    det := det_of_matrix_complex_lem_12 aux_sym_4553 D
    aeval := aeval_of_mvpoly_complex_lem aux_sym_4553 D
    elim := of_complex_lem_215
    indep := lin_indep_complex_lem_10 aux_sym_4553 D }

end aux_sym_5167.aux_sym_7037
