module
public import Proofs.General.AuxLemmas579
public import Proofs.Matrix.MatrixComplexExpEq3
public import Proofs.Measure.MeasureIntegrableIntegral31
public import Proofs.Matrix.MatrixComplexTendsto2
public import Proofs.Measure.MeasureIntegralMvpoly4
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq4
public import Proofs.Matrix.MatrixComplexExp11
public import Proofs.Matrix.MatrixComplex9
public import Proofs.Matrix.MatrixMod18
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq21
public import Proofs.Matrix.MatrixLinearMapSubmonoidEq
public import Proofs.Matrix.MatrixLinearMapComplex15
public import Proofs.MvPolynomial.MvpolyMatrixFinrank2
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq18
public import Proofs.Matrix.MatrixDetLinearMap5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_4786 (h_step_5210 : mvpolyMatrixComplexDef_24)
    (hBD : mvpolyMatrixLinIndepDef) (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    (h_step_8025 : mvpolyMatrixComplexDef_50) (h_step_36872 : auxDef_9123)
    (h_step_5049 : auxDef_10397) : auxDef_11304 :=
  aux_lem_32677 aux_lem_1897 aux_lem_33535
    aux_lem_6368 aux_lem_29129
    aux_lem_14862 aux_lem_3308 aux_lem_16265
    aux_lem_20340 aux_lem_25364
    aux_lem_26968 aux_lem_24670 hBD aux_lem_11827 h_step_5210
    h_step_15741 h_step_23062 h_step_20144 h_step_53567 h_step_8025 h_step_36872 h_step_5049

theorem aux_lem_8453 (h_step_5210 : mvpolyMatrixComplexDef_24)
    (h_step_49945 : mvpolyMatrixLinIndepDef_3) (hCD : mvpolyMatrixLinIndepDef_2)
    (h_step_15741 : matrixComplexDef_188) (h_step_23062 : matrixComplexDef_5)
    (h_step_20144 : matrixComplexDef_55) (h_step_53567 : matrixLinIndepComplexDef)
    (h_step_8025 : mvpolyMatrixComplexDef_50) (h_step_36872 : auxDef_9123)
    (h_step_5049 : auxDef_10397) : auxDef_11304 :=
  aux_lem_4786 h_step_5210
    (aux_lem_30921 h_step_49945 aux_lem_21307 hCD) h_step_15741 h_step_23062 h_step_20144 h_step_53567
    h_step_8025 h_step_36872 h_step_5049

end aux_sym_5167.aux_sym_6953
