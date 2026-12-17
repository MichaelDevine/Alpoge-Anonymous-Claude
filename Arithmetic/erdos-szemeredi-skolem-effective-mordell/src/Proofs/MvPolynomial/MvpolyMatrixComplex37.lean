module
public import Proofs.Measure.MeasureNumberFieldKaehler
public import Proofs.MvPolynomial.MvpolyMatrixLinIndep3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

def auxDef_9930 : Prop :=
  matrixLinIndepComplexDef_2 → matrixDetComplexDef_26

def auxDef_11520 : Prop :=
  mvpolyMatrixComplexDef_54 → mvpolyMatrixRingHomDef_4

def auxDef_8199 : Prop :=
  matrixLinIndepComplexDef → matrixDetComplexDef_26

end aux_sym_5167.aux_sym_6953
