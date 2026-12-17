import Mathlib
import Proofs.General.Det5
import Proofs.PowerSeries.PowerSeriesComplexDerivLe
import Proofs.IntermediateField.IntermediateFieldPolyDetLe
import Proofs.Matrix.MatrixComplexLe
import Proofs.General.AuxLemmas561
import Proofs.MvPolynomial.MvpolyIdealRingHom18
import Proofs.MvPolynomial.MvpolyIdealSubfield
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero2
import Proofs.MvPolynomial.MvpolyLocalizationComplex
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly
import Proofs.MvPolynomial.MvpolyPolySubmoduleLt
import Proofs.MvPolynomial.MvpolyFinsetCard15
import Proofs.MvPolynomial.MvpolyPolyMatrixDefs3
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealMem
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe3
import Proofs.Derivation.DerivationMvpolyMatrix39
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe10
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe3
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.aux_sym_214

theorem aux_lem_13138 (wz : intermediateFieldDerivationComplexDef_3 → auxDef_4220 → auxDef_13449 → auxDef_5472 → auxDef_2668) : AuxNs5464 :=
  ⟨AuxNs1677, AuxNs3448, aux_lem_25827, aux_lem_32213, aux_lem_16290, aux_lem_5908, aux_lem_12493, aux_lem_17160, aux_lem_15626, aux_lem_30133, wz,
    C.aux_lem_22977 C.aux_lem_3075, aux_lem_3640, aux_lem_23918, aux_lem_25408, aux_lem_7214, aux_lem_23488, aux_lem_12519, aux_lem_2280, aux_lem_12566,
    aux_lem_29454, aux_lem_23826, aux_lem_7031, aux_lem_14579, aux_lem_6695, aux_lem_29753, aux_lem_7712⟩

theorem aux_lem_25916 (l : AuxNs5464) : auxDef_4500 ∧ aux_sym_1448 ∧ intermediateFieldMvpolyFinrankDef_4 :=
  have h := AuxNs6402.aux_sym_214.aux_sym_10276
  ⟨(aux_lem_28438 l).1, (aux_lem_28438 l).2 h.alg h.reg (h.hyp h.alg (h.aux_sym_7138 h.alg (h.step h.alg h.exit h.lan)) h.det h.reg)
    AuxNs1566.K.aux_sym_214.aux_lem_16899 AuxNs1566.aux_lem_27011 (AuxNs1566.aux_lem_1761 (AuxNs1566.aux_lem_32255 aux_sym_2662.Z.aux_lem_13446))⟩

end AuxNs3786.aux_sym_214
