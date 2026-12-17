import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.NumberField.NumberFieldValuationDerivationLe
import Proofs.MvPolynomial.MvpolyPolyRingHomLe3
import Proofs.NumberField.NumberFieldMvpolyPoly32
import Proofs.General.AuxLemmas546
import Proofs.General.AuxLemmas478
import Proofs.Weierstrass.WeierstrassGaloisNumberField
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberFieldEq
import Proofs.NumberField.NumberFieldFinrankLinearMapLe3
import Proofs.General.AuxLemmas471
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe10
import Proofs.Weierstrass.WeierstrassPolyAlgHom2
import Proofs.General.AuxLemmas550
import Proofs.Weierstrass.WeierstrassGaloisIntermediateField3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe6
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_8946

theorem aux_lem_33163 : aux_sym_8266.X.aux_sym_6276 := aux_sym_8266.X.aux_lem_5030 aux_sym_8266.M.aux_lem_29524 aux_sym_8266.X.aux_lem_11579 aux_sym_8266.X.aux_lem_8895

theorem aux_lem_1898 : aux_sym_8266.Core.Core := aux_sym_8266.X.aux_lem_32530 aux_sym_8266.E.aux_lem_11813 aux_lem_33163

theorem aux_lem_16912 : aux_sym_8266.F.weierstrassNumberFieldFinrankDef_20 := aux_sym_8266.F.aux_lem_23445 aux_lem_1898 aux_sym_8266.L.aux_lem_17026

theorem aux_lem_13532 (h2 : aux_sym_8266.F.aux_sym_4354) : aux_sym_8266.F.weierstrassNumberFieldFinrankDef_11 :=
  aux_sym_8266.F.aux_lem_16104 aux_lem_16912 h2 aux_sym_8266.F.aux_lem_11077 aux_sym_8266.G.aux_lem_21193 aux_sym_8266.G.aux_lem_30495

theorem aux_lem_17365 (h2 : aux_sym_8266.F.aux_sym_4354) : aux_sym_8266.weierstrassNumberFieldFinrankDef_32 :=
  aux_sym_8266.F.aux_lem_17341 aux_sym_8266.F.aux_lem_22676 aux_sym_8266.F.aux_lem_22730 (aux_lem_13532 h2)

theorem aux_lem_23387 (h2 : aux_sym_8266.F.aux_sym_4354) : aux_sym_8266.weierstrassNumberFieldFinrankDef_67 := aux_sym_8266.F.aux_lem_33473 (aux_lem_17365 h2)

end aux_sym_8266.aux_sym_8946
