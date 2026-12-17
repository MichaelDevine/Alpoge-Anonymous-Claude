import Proofs.Metric.DistDefs
import Proofs.General.AuxLemmas273
import Proofs.Prime.PrimeLogFinsetEqZero
import Proofs.Matrix.MatrixDetLinearMapLe3
import Proofs.Derivation.DerivationMatrixDet15
import Proofs.Matrix.MatrixDetSubmoduleLe
import Proofs.Matrix.MatrixDetFinrankEq10
import Proofs.General.AuxLemmas63
import Proofs.Derivation.DerivationKaehlerLinearMap
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq6

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs391 aux_sym_5167.AuxNs105.AuxNs6835

theorem aux_sym_6007 : AuxStruct341 :=
  have s := aux_sym_2892.aux_lem_1603 aux_sym_7066
  { aux_sym_7738 := aux_sym_66.aux_sym_2113
    short := aux_sym_66.aux_lem_23381 aux_sym_66.aux_lem_15367 aux_sym_66.aux_lem_493
    bracket := aux_sym_66.aux_lem_8848
    aux_sym_2690 := aux_sym_66.aux_lem_14748 aux_sym_66.aux_lem_8848
    aux_sym_6266 := AuxNs5957.aux_sym_1777
    ext := AuxNs5957.aux_lem_4631
    closure := AuxNs289.aux_lem_5944
    lift := AuxNs1934.AuxNs47.aux_lem_6583
    cut := AuxNs1934.AuxNs47.aux_lem_11932
    aux_sym_6031 := aux_sym_7066
    parameters := fun a => aux_lem_12761 s a 0
    factor := fun a => s.factor a _ _ (aux_lem_22057 (i := 1) (j := 2) s.aux_sym_8186) (aux_lem_15423 s a s.root 0)
      (aux_lem_15423 s a s.height 0)
    aux_sym_2624 := One.aux_sym_9647 }

end aux_sym_5167.V.AuxNs1303
