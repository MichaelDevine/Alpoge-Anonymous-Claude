module
public import Proofs.MvPolynomial.MvpolyAlgHomCard2
public import Proofs.Finset.FinsetCardLt
public import Proofs.Finset.FinsetCoeffFinsuppMem
public import Proofs.MvPolynomial.MvpolyMatrixFinsetMem
public import Proofs.Matrix.MatrixMod4
public import Proofs.Finset.FinsetCardCoeffLt
public import Proofs.Finset.FinsetCoeffFinsuppMem2
public import Proofs.Finset.FinsetCardCoeffEqZero
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule21
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleInjective
public import Proofs.Finset.FinsetCard2
public import Proofs.Matrix.MatrixFinsetCardEqZero
public import Proofs.Finset.FinsetCardCoeffMem
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap6
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapIff3
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq22
public import Proofs.Submodule.SubmoduleLinearMap
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule36
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule3
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe4
public import Proofs.General.AuxLemmas270
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule15
public import Proofs.MvPolynomial.MvpolyMatrixDefs2
public import Proofs.LinearMap.LinearMapMod
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule20
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq13
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq14
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleIff3
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule13
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq4
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEqZero2

@[expose] public section

universe u

namespace aux_sym_5167.aux_sym_6953.AuxNs41

theorem aux_lem_2092 : finsetCardDef_7.{u} :=
  aux_lem_24033 aux_lem_22801 aux_lem_20912

theorem aux_lem_14904 : cardDef_22.{u} :=
  aux_lem_8731 aux_lem_5403 aux_lem_27191
    aux_lem_12208 aux_lem_11229
    (aux_lem_20169 aux_lem_17570)
    (aux_lem_6892 aux_lem_3281 aux_lem_17570) aux_lem_2092

theorem aux_lem_28760 : cardDef_68.{u} :=
  aux_lem_14501 aux_lem_14904 aux_lem_2092 aux_lem_27191

theorem aux_lem_4809 : cardDef_41.{u} := aux_lem_14442 aux_lem_28760

theorem aux_lem_8645 : ringHomCardDef_2.{u} := aux_lem_28053 aux_lem_28760

theorem aux_lem_33327 : algHomDef_103.{u} :=
  aux_lem_25284 aux_lem_20728 aux_lem_21935 aux_lem_25716
    aux_lem_28660

theorem aux_lem_2529 : algHomDef_55.{u} :=
  aux_lem_29335 aux_lem_21935 aux_lem_25716

theorem aux_lem_25854 : idealDef_8.{u} := aux_lem_12712

theorem aux_lem_22986 : linearMapAlgHomDef_6.{u} :=
  aux_lem_17200 aux_lem_21935 aux_lem_25716

theorem aux_lem_13133 : auxDef_6728.{u} := aux_lem_7451 aux_lem_20728

theorem aux_lem_1562 : mvpolyMatrixDef_23.{u} :=
  aux_lem_24529 aux_lem_14848

theorem aux_lem_4258 : mvpolyMatrixIdealDef_8.{u} :=
  aux_lem_11691 aux_lem_4809 aux_lem_16689
    (aux_lem_17087 aux_lem_1319)

theorem aux_lem_16193 : mvpolyIdealLocalizationDef_6 :=
  aux_lem_20525 aux_lem_8645 aux_lem_4258
    (aux_lem_10823 aux_lem_1562) aux_lem_33327 aux_lem_26065
    aux_lem_1350 aux_lem_16666 aux_lem_13141

end aux_sym_5167.aux_sym_6953.AuxNs41
