import Proofs.Derivation.DerivationMatrixDetEq12
import Proofs.Complex.RingHomAlgHomComplexMem
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankEq4
import Proofs.MvPolynomial.MvpolyPolyMatrixMem9
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly138
import Proofs.Derivation.DerivationMatrixDetEqZero6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq38
import Proofs.MvPolynomial.MvpolyMatrixDetEq64
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero9
import Proofs.Derivation.DerivationMvpolyPolyIff2
import Proofs.MvPolynomial.MvpolySubmoduleIdeal32
import Proofs.Derivation.DerivationMvpolyPolyIff4
import Proofs.General.AuxLemmas1605
import Proofs.MvPolynomial.MvpolyPolyIdealEq23
import Proofs.MvPolynomial.MvpolyMatrixDetEq67
import Proofs.Derivation.DerivationMvpolyPolyIff3
import Proofs.Matrix.MatrixMod40

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_7961.aux_sym_8303

theorem aux_sym_8784 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (wz : aux_sym_2902.auxDef_628) : auxDef_7493 :=
  of_ring_hom_lem_36 (fun _ _ _ hm _ _ _ aux_sym_2124 => co hm aux_sym_2124 aux_lem_21571 wz) fun _ _ _ hm => AuxNs6831.aux_decl_411 a2 aux_sym_1033 aux_sym_9575 three_pos dvd_rfl hm
theorem tor : auxDef_11570 := aux_lem_8944 P.aux_lem_4397 aux_lem_20407
theorem aux_decl_228 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (wz : aux_sym_2902.auxDef_628) (aux_sym_5243 : aux_sym_2902.auxDef_7869) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (c2 : aux_sym_2962.auxDef_8715)
    (el : aux_sym_2962.nhdsNormExpDef) (aux_sym_6360 : aux_sym_5566.auxDef_4223) (r1 : aux_sym_5566.auxDef_3761) (r2 : aux_sym_5566.auxDef_10264) (aux_sym_1252 : aux_sym_5566.subringFinsetCardDef) (aux_sym_8663 : aux_sym_5566.auxDef_11238) (aux_sym_1726 : aux_sym_5566.auxDef_10987) (aux_sym_5495 : AuxNs1543) : aux_sym_2010 :=
  have aux_sym_7230 := P.aux_sym_3864 ch aux_sym_1524 P.aux_sym_4680
  have fr := P.aux_sym_4794 ch aux_sym_1524 aux_sym_7230
  P.aux_lem_5058 c2 aux_sym_5243 P.int P.aux_decl_209 (aux_lem_28134 aux_sym_6360 tor aux_lem_16625) aux_lem_21571 aux_lem_1424 aux_lem_17605 aux_sym_5495 (aux_sym_8784 a2 aux_sym_1033 aux_sym_9575 wz)
    (P.gen ch aux_sym_1524 aux_lem_21571 aux_sym_7230 (P.aux_sym_138 aux_lem_21571 aux_sym_7230 (P.aux_lem_5519 P.aux_sym_1457 aux_sym_7230 el) (P.aux_lem_2054 ch aux_sym_1524 aux_sym_1033 P.aux_sym_5331)))
    (aux_sym_10918 aux_lem_17074 (aux_sym_4504.aux_sym_3159.aux_sym_8831 r1 r2 aux_sym_1252 aux_sym_8663 aux_sym_1726)) fr (P.aux_sym_358 a2 aux_sym_1033 aux_lem_21571 P.aux_decl_209 aux_sym_7230 aux_lem_14546 fr) (P.aux_sym_9143 aux_sym_1524 aux_lem_21571 aux_sym_7230)

end aux_sym_6671.aux_sym_7961.aux_sym_8303
