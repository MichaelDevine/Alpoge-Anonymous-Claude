module
public import Proofs.General.AuxLemmas1035
public import Proofs.Matrix.MatrixZmodPrime18
public import Proofs.PowerSeries.PowerSeriesMatrixRingHom3
public import Proofs.PowerSeries.PowerSeriesSubringZmod3
public import Proofs.PowerSeries.PowerSeriesZmodPrime3

@[expose] public section

namespace AuxNs3019

theorem aux_lem_5946 (hS : mvpolyPolyRingHomDef) (aux_sym_5952 : complexDef_569) (hL : auxDef_3268) :
    matrixZmodComplexDef_17 ∧ matrixZmodDef_19 ∧ zmodComplexDef_3 ∧ ringHomZmodComplexDef ∧ zmodDef_293 ∧
      zmodComplexDef_18 ∧ zmodComplexDef_7 :=
  ⟨aux_lem_15808, aux_lem_15322, aux_lem_29546, aux_lem_1020, aux_lem_24577 hL,
    aux_lem_30211 hS aux_sym_5952, aux_lem_16177⟩

end AuxNs3019
