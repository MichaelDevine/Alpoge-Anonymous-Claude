import Proofs.General.AuxLemmas328
import Proofs.IntermediateField.IntermediateFieldAlgHomIUnion2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldMem
import Proofs.Finrank.FinrankAlgHom
import Proofs.Convex.ConvexPolyComplex
import Proofs.General.AuxLemmas110
import Proofs.Convex.ConvexAlgHomComplex
import Proofs.Complex.AlgHomComplex2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom2
import Proofs.General.SubgroupCard
import Proofs.IntermediateField.IntermediateFieldPolyFinrankMem2
import Proofs.General.RingHomAlgHom
import Proofs.General.AuxLemmas525
import Proofs.IntermediateField.IntermediateFieldPolyFinrank4
import Proofs.IntermediateField.IntermediateFieldRingHomAlgHom5
import Proofs.MvPolynomial.MvpolyMatrixLocalRingLt
import Proofs.MvPolynomial.MvpolyMatrixCoeff
import Proofs.MvPolynomial.MvpolyRingHomAlgHom3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq10
import Proofs.NumberField.NumberFieldIdealLocalRingMem
import Proofs.General.AuxLemmas441

namespace aux_sym_4033

theorem aux_lem_7649 : AuxStruct340 where
  fld_277 := aux_lem_13229
  hull := aux_lem_17347
  fld_1866 := aux_lem_10127
  fld_2979 := aux_lem_28224
  aux_sym_3472 := aux_lem_29789
  fld_2975 := aux_lem_19848
  fld_307 := aux_lem_14159
  monodromy := aux_lem_14771
  generation := aux_lem_21485
  fld_1835 := aux_lem_26362
  aux_sym_4581 := AuxNs5734
  constants := AuxNs3560
  irrational := aux_lem_21030
  fld_557 := aux_lem_6857
  fld_736 := aux_lem_20284
  aux_sym_8652 := aux_lem_2501
  fld_488 := aux_lem_25655
  fld_1626 := aux_lem_11694
  generated := aux_lem_12814

theorem aux_lem_10233 : intermediateFieldDef_67 :=
  have h := aux_lem_7649.hull aux_lem_7649.fld_277
  aux_lem_7649.fld_736 (aux_lem_7649.fld_1866 (AuxNs4559 aux_lem_11880) h) aux_lem_7649.fld_2979 (aux_lem_7649.fld_557 h
    (aux_lem_7649.aux_sym_4581 h (aux_lem_7649.generation (aux_lem_7649.monodromy aux_lem_7649.aux_sym_3472 (aux_lem_7649.fld_307 aux_lem_7649.fld_2975)))
      aux_lem_7649.fld_1835) (aux_lem_7649.constants aux_lem_7649.fld_277) aux_lem_7649.irrational)

end aux_sym_4033
