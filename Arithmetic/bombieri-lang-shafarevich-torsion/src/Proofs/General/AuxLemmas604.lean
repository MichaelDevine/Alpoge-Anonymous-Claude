module
public import Proofs.MvPolynomial.MvpolyMatrixRingHom17
public import Proofs.Submodule.SubmoduleLinearMap3
public import Proofs.Derivation.DerivationMvpolyMatrixEq34
public import Proofs.MvPolynomial.MvpolyPrimeEvalEq
public import Proofs.Derivation.DerivationSubmoduleLinearMapEq
public import Proofs.MvPolynomial.MvpolyLinearMapAlgHom
public import Proofs.Derivation.DerivationLinearMapFinsetEq2
public import Proofs.Derivation.DerivationMvpolyZmodEq
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom12
public import Proofs.MvPolynomial.MvpolyRingHomPrimeEq2
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq8
public import Proofs.Submodule.SubmoduleAlgHomFinsetEq
public import Proofs.MvPolynomial.MvpolyMatrixDet105
public import Proofs.Derivation.DerivationLinearMapAlgHom3
public import Proofs.Derivation.DerivationAlgHomSubalgebra
public import Proofs.Prime.RingHomPrimeFinsetEqZero
public import Proofs.Prime.PrimeFinsetSumMem
public import Proofs.Prime.PrimeDefs
public import Proofs.Submodule.SubmoduleIdealRingHomEq
public import Proofs.Localization.LocalizationRingHomAlgHom4
public import Proofs.Matrix.MatrixDetSubmodule8
public import Proofs.Matrix.MatrixFinsetSum6
public import Proofs.Matrix.MatrixSubmoduleLinIndep2
public import Proofs.Matrix.MatrixDetFinsetEqZero
public import Proofs.LinearMap.LinIndepLinearMapFinset
public import Proofs.Prime.RingHomAlgHomPrimeExists
public import Proofs.MvPolynomial.MvpolyMatrixRingHomEq2
public import Proofs.Matrix.MatrixSubmoduleRingHomEq5
public import Proofs.Derivation.DerivationRingHomAlgHomMem
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom13
public import Proofs.MvPolynomial.MvpolySubmoduleRingHomEq2
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom18
public import Proofs.Derivation.DerivationSubmoduleLinearMapEq2
public import Proofs.Finset.FinsetSum4
public import Proofs.Derivation.DerivationLinearMapRingHom

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

theorem aux_lem_24590 : auxDef_642 := aux_lem_19573 aux_lem_30552

theorem aux_lem_9810 : ringHomAlgHomPrimeDef_6 := aux_lem_24276 aux_lem_24590

theorem aux_lem_24038 : ringHomAlgHomPrimeDef := aux_lem_12738 aux_lem_2547

theorem aux_lem_6969 : AuxNs5208 :=
  aux_lem_6222 (aux_lem_12059 (aux_lem_8493 aux_lem_9810) aux_lem_24038)
    (aux_lem_29302 aux_lem_5735 aux_lem_24038)

theorem aux_sym_166 : auxDef_181 := aux_lem_19026 aux_lem_24038

theorem aux_lem_26747 : linearMapAlgHomPrimeDef :=
  aux_lem_12955 aux_lem_7152 aux_lem_28833 aux_lem_19422

theorem aux_lem_3967 : ringHomPrimeSumDef := aux_lem_5185 aux_lem_2547

theorem aux_lem_22066 : submoduleRingHomDef_2 := aux_lem_25835 aux_lem_28888

theorem aux_lem_577 : auxDef_196 :=
  aux_lem_20303 aux_lem_3967 aux_sym_166 aux_lem_25857 aux_lem_22066

theorem aux_lem_27250 : ringHomPrimeEvalDef :=
  aux_lem_29091 aux_lem_3967 aux_sym_166 aux_lem_25857 aux_lem_22066

theorem aux_lem_15310 : mvpolyRingHomAlgHomDef_15 :=
  aux_lem_14171 aux_lem_3967 aux_lem_6969 aux_lem_577 aux_lem_21958

theorem aux_sym_7831 : AuxNs279 :=
  aux_lem_5804 (aux_lem_30138 aux_lem_9810 aux_lem_3967 aux_lem_6969) aux_lem_15310
    aux_lem_577

theorem aux_lem_12431 : mvpolyRingHomPrimeDef_6 :=
  aux_lem_31639 (aux_lem_5205 aux_lem_24590 aux_lem_5735) aux_lem_577
    aux_lem_15310

theorem aux_lem_14450 : mvpolyEvalDef_7 :=
  aux_lem_15884 aux_sym_7831
    (aux_lem_29240 aux_lem_25982 aux_sym_3219
      (aux_lem_22321 aux_lem_21958) aux_lem_12431)
    (aux_lem_26340 aux_lem_9810 aux_lem_27250)
    (aux_lem_4674 (aux_lem_827 aux_lem_26747 aux_lem_9601))

theorem aux_lem_21952 : ringHomAlgHomPrimeDef_4 :=
  aux_lem_14065 aux_lem_22060 aux_lem_14450

end aux_sym_5167.aux_sym_6953.AuxNs60
