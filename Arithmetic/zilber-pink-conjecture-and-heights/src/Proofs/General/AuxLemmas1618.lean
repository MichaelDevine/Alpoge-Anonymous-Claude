import Proofs.General.AuxDefs56
import Proofs.General.AuxLemmas1647
import Proofs.General.AuxLemmas1636
import Proofs.General.AuxLemmas1597
import Proofs.Matrix.MatrixTraceSubmoduleMem5
import Proofs.Matrix.MatrixDetTrace61
import Proofs.MvPolynomial.MvpolyAlgHomComplex12
import Proofs.General.AuxLemmas1671
import Proofs.Submodule.SubmoduleSubgroupComplex2
import Proofs.Finset.FinsetMod43
import Proofs.Matrix.MatrixSubmoduleLinearMapInjective
import Proofs.MvPolynomial.MvpolyComplexFinsetNeZero
import Proofs.MvPolynomial.MvpolyMatrixSubmodule55
import Proofs.MvPolynomial.MvpolyMatrixSubmodule86
import Proofs.Matrix.MatrixSubmoduleComplexLe
import Proofs.Polynomial.PolyMatrixSubmoduleLe5
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyDefs2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly160

set_option autoImplicit false
namespace AuxNs5875.J
open aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_10509
theorem aux_sym_110 : aux_sym_4376 := aux_sym_6742.aux_lem_15213 aux_lem_4410.G aux_sym_3620.aux_decl_371 AuxNs893.K.aux_sym_1573 (AuxNs4663.aux_lem_19956 ⟨⟩) aux_sym_9078.aux_sym_3096.aux_sym_2249.aux_decl_287
theorem aux_lem_28371 (t : complexProdDef_9) : complexProdDef_22 := B.aux_lem_5713 aux_lem_4410 aux_lem_6225 aux_sym_3620.aux_decl_371 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (B.aux_sym_7739 aux_lem_4410 aux_lem_6225 (aux_lem_24665 ⟨⟩)) t
theorem aux_lem_16925 : complexDef_656 := aux_sym_7689.aux_lem_16925 aux_lem_4410 aux_lem_6225 (aux_lem_24665 ⟨⟩) (aux_lem_6032 ⟨⟩) (aux_lem_13943 ⟨⟩)
theorem aux_sym_9119 : complexCardDef_2 := aux_sym_8303.aux_sym_9119 aux_sym_3620.aux_decl_371 (aux_lem_7151 ⟨⟩)
theorem aux_sym_8351 : auxDef_3621 := aux_sym_8303.aux_sym_8351 aux_lem_4410 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_25454 ⟨⟩)
theorem aux_sym_9982 : auxDef_13616 := aux_sym_204 aux_lem_4410 aux_lem_6225 (aux_lem_11215 ⟨⟩) (aux_lem_1332 ⟨⟩) (aux_lem_28071 ⟨⟩) (aux_lem_14139 ⟨⟩) (aux_lem_7151 ⟨⟩) (aux_lem_19035 ⟨⟩)
theorem aux_sym_283 : AuxNs189 := P.aux_sym_283 aux_lem_4410.G aux_lem_4410.k aux_lem_4410.h0 AuxNs893.K.aux_sym_1573 AuxNs893.K.aux_sym_369 (AuxNs1620.aux_lem_26234 aux_sym_4729.K.AuxNs366.aux_sym_1298 aux_sym_4729.K.AuxNs366.aux_sym_407 aux_sym_4729.K.AuxNs366.aux_sym_4696)
theorem aux_sym_8578 : auxDef_12190 := P.aux_sym_8578 aux_lem_4410.G aux_lem_4410.h0
theorem aux_lem_81 : aux_sym_4729.B.auxDef_4466 := aux_sym_4729.B.aux_lem_81 AuxNs4002.aux_sym_1139 aux_sym_4729.B.AuxNs3076.aux_sym_378 (aux_sym_4729.B.AuxNs3076.aux_sym_5615 aux_sym_4729.B.AuxNs3076.aux_sym_378)
theorem aux_lem_11626 (t : complexProdDef_9) (s : auxDef_6004) (d : auxDef_1155) (h : ∃ S, auxDef_37 S) : subgroupDef_27 := h.elim fun S e =>
  aux_sym_7689.aux_sym_6802 aux_lem_6225.base (aux_lem_11215 ⟨⟩) (aux_lem_1332 ⟨⟩) aux_lem_16925 aux_sym_9119 aux_sym_8351 s aux_sym_9982 d S (aux_sym_7689.aux_lem_32754 aux_lem_4410 aux_lem_6225 (aux_lem_26218 ⟨⟩) (aux_lem_7589 ⟨⟩) (aux_lem_15462 ⟨⟩) aux_sym_3620.aux_decl_371
    (AuxNs4663.aux_lem_19956 ⟨⟩) aux_sym_4729.U.aux_sym_9569 t aux_lem_16925 (aux_lem_28371 t) aux_sym_110 S (aux_lem_33410 ⟨⟩ S e))
theorem aux_lem_1381 (s : auxDef_6004) (F : ℕ → ℕ) (g : aux_sym_4729.AuxStruct114 F) (l : ∀ R, aux_sym_4729.aux_sym_6058 R → F R ≤ ack 11 R) :
    auxDef_9501 F → auxDef_10081 F → auxDef_11598 F → auxDef_12097 F → auxDef_6101 F → subgroupComplexDef_6 :=
  AuxNs6554.aux_lem_11941 aux_lem_4410 AuxNs893.J.aux_lem_23196 AuxNs893.J.aux_sym_2362.alg AuxNs4002.aux_sym_1139 aux_sym_4729.K.AuxNs366.aux_sym_1298 aux_sym_9119 s aux_sym_9982 aux_lem_81 (AuxNs893.J.aux_lem_19255 AuxNs893.J.aux_sym_5108 AuxNs893.J.aux_sym_110) F g l
end AuxNs5875.J
