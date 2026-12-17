import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankMem2
import Proofs.MvPolynomial.MvpolyMatrixComplexLe12
import Proofs.General.AuxLemmas1655
import Proofs.Derivation.DerivationMvpolyPolyLe4
import Proofs.MvPolynomial.MvpolyPolyIdealEq20
import Proofs.MvPolynomial.MvpolyPolyRingHom82
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixLe8
import Proofs.Matrix.MatrixDetLinearMapLe8
import Proofs.MvPolynomial.MvpolyMatrixDet201
import Proofs.MvPolynomial.MvpolyPolyRingHom93
import Proofs.MvPolynomial.MvpolyPolyRingHom92
import Proofs.Matrix.MatrixFinrankSubmodule22
import Proofs.MvPolynomial.MvpolyAlgHomComplex11
import Proofs.General.AuxLemmas1662

set_option autoImplicit false
namespace aux_sym_4729.Z.AuxNs366
open aux_sym_6671 aux_sym_6671.Z
structure AuxStruct3 : Prop where
  (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_6249 : aux_sym_10665.aux_sym_4547) (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_3953 : G.complexAnalyticDef_7) (aux_sym_866 : G.complexDistDef) (aux_sym_3354 : aux_sym_5475) (hk : aux_sym_2902.aux_sym_7685) (pc : aux_sym_2902.aux_sym_5976)
  (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (f1 : aux_sym_9078.F.aux_sym_918) (aux_sym_1524 : aux_sym_9078.F.auxDef_11238) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (t1 : aux_sym_9078.aux_sym_2976) (ci : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853)
  (g1 : aux_sym_2859.aux_sym_5369) (aux_sym_8244 : aux_sym_2859.aux_sym_10335) (p1 : aux_sym_9078.aux_sym_3096.aux_sym_918) (p2 : aux_sym_9078.aux_sym_3096.aux_sym_3199) (aux_sym_838 : aux_sym_9078.aux_sym_3096.aux_sym_7320) (aux_sym_9137 : AuxNs893.H.numberFieldPlaceMvpolyDef_36 (aux_sym_3620.aux_sym_8248 20))
theorem aux_lem_14135 (o : AuxStruct3) (aux_sym_407 : K.auxDef_9569) (aux_sym_4955 : idealDef_80 → mvpolyPolyCoeffDef_2) (aux_sym_2268 : auxDef_4029) (lv : auxDef_11346) (fr : auxDef_9714) : aux_sym_7072 :=
  have aux_sym_5807 := AuxNs34.aux_sym_5807 o.cn o.aux_sym_1771 o.a2 aux_sym_6671.Z.A.aux_lem_14740 (AuxNs34.aux_sym_7594 o.hk o.pc)
  have sp := AuxNs6209.aux_sym_4680 o.p1 o.p2
  have eq := MvpolyPolyNs57.aux_sym_7987 o.p1 o.p2 o.aux_sym_838
  have aux_sym_5721 := AuxNs2539.aux_sym_1820 aux_sym_407 o.f1 o.a2 o.p1 o.aux_sym_838
  aux_sym_4729.Z.aux_decl_53 aux_sym_5807 o.h0 o.aux_sym_8244 (AuxNs6209.aux_lem_23040 o.aux_sym_1524) eq sp (MvpolyPolyNs57.aux_sym_7902 o.p1 o.p2 o.aux_sym_838 sp) (AuxNs2539.aux_sym_4440 o.a2 o.p1 o.p2)
    (aux_sym_2268 o.aux_sym_9137 AuxNs2714.aux_sym_1982 eq sp (AuxNs2740.aux_lem_7609 o.aux_sym_1524 o.a2 o.f1 o.p1) (AuxNs2607.aux_sym_5995 o.f1 (aux_sym_4955 aux_sym_5721) aux_sym_5721) AuxNs2539.aux_lem_90 (AuxNs2539.aux_sym_6499 o.p1 o.aux_sym_838))
    (aux_sym_360.aux_decl_306 o.aux_sym_5355 o.cn (aux_sym_9554.aux_sym_525 (aux_sym_6671.Z.AuxNs366.aux_lem_9457 o.cn o.aux_sym_1771 o.aux_sym_6249) o.cn) (AuxNs34.aux_sym_7063 o.aux_sym_5355 o.ci) (MvpolyPolyNs42.aux_sym_5929 o.t1 L.aux_lem_6194 L.aux_lem_11768 o.aux_sym_3953 o.aux_sym_866 o.aux_sym_3354)
      aux_sym_5807 AuxNs3024.pow AuxNs3024.aux_lem_26603 AuxNs3024.aux_lem_2995 (AuxNs5188.aux_lem_15109 o.cn) AuxNs2087.aux_lem_23780) lv (AuxNs34.aux_lem_32752 o.g1 o.aux_sym_5212 aux_sym_6671.Z.A.aux_lem_2220 (AuxNs34.aux_sym_7594 o.hk o.pc) K.AuxNs366.aux_sym_4696 fr)
end aux_sym_4729.Z.AuxNs366
