module
public import Proofs.Complex.SubgroupComplex3
public import Proofs.Matrix.MatrixSubgroupZmodIff
public import Proofs.Matrix.MatrixSubgroupPrime
public import Proofs.Matrix.MatrixSubgroupZmod5
public import Proofs.Matrix.MatrixSubgroupZmod7
public import Proofs.Matrix.MatrixSubgroupZmod8
public import Proofs.Matrix.MatrixDetPrimeEq3
public import Proofs.Matrix.MatrixDetSubgroupEq3
public import Proofs.Matrix.MatrixRingHomSubgroupEq2
public import Proofs.Matrix.MatrixDetSubgroupEq2
public import Proofs.Weierstrass.WeierstrassMatrixSubgroup
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries14
public import Proofs.Matrix.MatrixZmodCoprime
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries15
public import Proofs.Weierstrass.WeierstrassSubgroupZmod
public import Proofs.Matrix.MatrixSubgroupComplexMem
public import Proofs.Weierstrass.WeierstrassComplexDerivLe

@[expose] public section

namespace AuxNs3019

theorem aux_lem_27675 (h_step_22239 : weierstrassPrimeDef_13) (h_step_45062 : matrixPrimeDef_4)
    (h_step_20964 : primeDef_177) (h_step_8788 : AuxNs2990) : weierstrassDef_57 :=
  have h_step_48755 := aux_lem_32923 aux_lem_25247 aux_lem_2295 h_step_45062
  have h_step_17145 := aux_lem_30867 aux_lem_25247 aux_lem_2295
  have hType := aux_lem_30978 aux_lem_5429
  have h_step_42579 := aux_lem_5345 aux_lem_26319 aux_lem_10290
    aux_lem_12671 hType
  aux_lem_996 h_step_22239 h_step_48755 h_step_17145 aux_lem_5429
    (aux_lem_13599 hType h_step_42579 h_step_48755 h_step_17145 h_step_20964 aux_lem_25247
      aux_lem_2295)
    (aux_lem_28522 (aux_lem_8383 h_step_8788) aux_lem_12828)

theorem aux_lem_1655 (h_step_22239 : weierstrassPrimeDef_13) (h_step_45062 : matrixPrimeDef_4)
    (h_step_20964 : primeDef_177) (h_step_8788 : AuxNs2990) (h_step_18257 : weierstrassComplexDef_31)
    (h_step_56114 : AuxNs1978) (h_step_5368 : weierstrassDef_51) (h_step_4470 : weierstrassDef_37)
    (h_step_33250 : auxDef_8808) (h_step_48398 : auxDef_10935) : auxDef_13516 := fun h_step_30895 hMod =>
  aux_lem_32378 h_step_18257 h_step_56114 aux_lem_6913 h_step_5368
    (aux_lem_27675 h_step_22239 h_step_45062 h_step_20964 h_step_8788) h_step_4470 (h_step_48398 h_step_30895).2.2.2
    (h_step_33250 h_step_30895) (h_step_48398 h_step_30895).1 hMod

end AuxNs3019
