import Proofs.WittVector.WittMvpolyMatrix32
import Proofs.WittVector.MeasurableMeasureWittEq2
import Proofs.WittVector.WittZmodPrime4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_5167.aux_sym_10058

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def matrixZmodFinsetDef_2 (ξ : matrixZmodNnrealDef_2 W n) (E : G.AuxStruct196 dep → aux_sym_1797 → ZMod (p ^ n)) (y : ι → AuxNs265 p)
    (T : Finset (aux_sym_9450.aux_sym_384 dep)) : W.M.F :=
  ξ E (Matrix.of (G.aux_sym_53 dep y fun α => Pi.single α 1)) (G.wt dep (aux_sym_4076 T) 0)

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs1517
