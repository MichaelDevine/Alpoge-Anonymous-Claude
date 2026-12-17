import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.General.AuxLemmas93
import Proofs.NumberField.NumberFieldPoly2
import Proofs.NumberField.NumberFieldPolyLinearMap2
import Proofs.NumberField.NumberFieldPoly
import Proofs.Matrix.MatrixZmodPrimeEq6
import Proofs.General.AuxLemmas27
import Proofs.General.AuxLemmas190
import Proofs.General.AuxLemmas91
import Proofs.NumberField.NumberFieldPlaceFinrankLe13
import Proofs.NumberField.NumberFieldFinrankLog19
import Proofs.General.AuxLemmas64
import Proofs.General.AuxLemmas585
import Proofs.General.AuxLemmas325
import Proofs.NumberField.NumberFieldLe

namespace aux_sym_5167.aux_sym_10058.aux_sym_388.AuxNs5527
open aux_sym_4249 AuxNs477

theorem aux_decl_722 : AuxNs21.AuxNs1676 := fun F _ _ T s m J hyp one aux_sym_5952 =>
  AuxNs4887.aux_sym_388.aux_lem_1086 (aux_lem_16742 (G.aux_sym_1987.elim aux_nonempty_lem_94)) AuxNs4887.aux_sym_388.aux_lem_18198
    AuxNs263.aux_lem_28236
    (aux_lem_9910 aux_lem_12615 aux_lem_23403) aux_sym_8425 aux_lem_21790 (aux_lem_28008 AuxNs4129.aux_lem_17218)
    AuxNs4887.aux_sym_388.aux_sym_6199 AuxNs4887.aux_sym_388.aux_sym_7389 F T s m J hyp one (by rwa [AuxNs4887.aux_sym_388.numberFieldFinrankLogDef_71, add_comm])

theorem aux_lem_24952 : InequalityFixedDegreeInternal := fun t F _ _ x h₀ h₁ => by
  have := AuxNs21.aux_lem_7324 aux_decl_722 t F x h₀ h₁
  rwa [AuxNs21.aux_sym_217, add_comm _ (numberFieldFinrankLogDef_102 F)] at this

end aux_sym_5167.aux_sym_10058.aux_sym_388.AuxNs5527
