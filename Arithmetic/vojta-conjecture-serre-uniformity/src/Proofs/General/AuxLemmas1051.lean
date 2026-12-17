module
public import Proofs.General.AuxLemmas1049
public import Proofs.General.AuxLemmas1045
public import Proofs.General.AuxEqLemmas20
public import Proofs.General.AuxLemmas1021
public import Proofs.General.AuxLemmas1060
public import Proofs.Matrix.MatrixZmodEq
public import Proofs.Matrix.MatrixMod22
public import Proofs.General.AuxLemmas1074
public import Proofs.General.AuxLemmas1043
public import Proofs.Complex.ComplexLogFinsetEq
public import Proofs.General.AuxLemmas1052
public import Proofs.Topology.ComplexFilter4
public import Proofs.NumberField.NumberFieldFinrankLog36
public import Proofs.NumberField.NumberFieldFinrankPrimeLe3
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace3
public import Proofs.Matrix.MatrixMod26
public import Proofs.General.AuxLemmas1085
public import Proofs.General.AuxLemmas1083
public import Proofs.PowerSeries.PowerSeriesFinset
public import Proofs.MvPolynomial.MvpolyPolyNnreal
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix21
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHomMem
public import Proofs.Weierstrass.WeierstrassRingHomComplexEq2
public import Proofs.Finrank.FinrankMod6
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq15
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank11
public import Proofs.General.AuxLemmas1013
public import Proofs.NumberField.NumberFieldLog9
public import Proofs.Matrix.MatrixDetSubmoduleIff4
public import Proofs.MvPolynomial.MvpolyPolySubmodule36
public import Proofs.Matrix.MatrixZmodCard
public import Proofs.General.AuxLemmas1237
public import Proofs.MvPolynomial.MvpolyMatrixDet153
public import Proofs.General.AuxLemmas1059
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationExists2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixExists4

@[expose] public section

namespace AuxNs3019

theorem aux_lem_26786 : complexDef_569 ∧ complexDef_539 ∧ normLogDef_3 ∧ auxDef_3268 ∧ complexDef_59 ∧ cardDef_88 :=
  aux_lem_3644

theorem aux_lem_5317 : mvpolyPolyRingHomDef :=
  aux_lem_20579 aux_lem_1193

theorem aux_lem_16417 : matrixZmodComplexDef_17 ∧ matrixZmodDef_19 ∧ zmodComplexDef_3 ∧ ringHomZmodComplexDef ∧ zmodDef_293 ∧
    zmodComplexDef_18 ∧ zmodComplexDef_7 :=
  aux_lem_5946 aux_lem_5317 aux_lem_26786.1 aux_lem_26786.2.2.2.1

theorem aux_lem_13880 : AuxNs6365 :=
  aux_lem_11104 aux_lem_33497 aux_lem_16417.2.1 aux_lem_16417.2.2.1 aux_lem_16417.2.2.2.1
    aux_lem_16417.2.2.2.2.2.1 aux_lem_26786.2.2.2.1 aux_lem_16417.2.2.2.2.1 aux_lem_26786.1 aux_lem_26786.2.1
    aux_lem_2456

theorem aux_lem_5427 : zmodPrimeDef_22 :=
  aux_lem_16762 aux_lem_33497 aux_lem_26786.1 aux_lem_26786.2.1 aux_lem_26786.2.2.2.2.2
    aux_lem_18662 aux_lem_32085 aux_lem_14070
    aux_lem_30813 aux_lem_26786.2.2.1

theorem aux_lem_23351 : AuxNs6016 := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h⟩ := aux_lem_13880 p t hp ht
  exact aux_lem_5427 p t N₀ m₀ c F hp ht h

theorem aux_lem_8709 : weierstrassComplexDef_6 :=
  aux_lem_29161 aux_sym_6140

theorem aux_lem_25789 : aux_sym_3910 :=
  aux_lem_29114 aux_lem_12242 aux_lem_8709 aux_lem_4624
    aux_sym_6140 (aux_lem_21631 aux_lem_8709 aux_lem_4624)
    aux_lem_26786.2.2.2.2.1 aux_lem_5317 aux_lem_16417.2.1 aux_lem_16417.2.2.1
    aux_lem_16417.2.2.2.2.2.1 aux_lem_26786.1 aux_lem_26786.2.2.2.1 aux_lem_25532

theorem aux_lem_7091 : mvpolyMatrixZmodDef :=
  aux_lem_28535 aux_lem_16417.2.1 aux_lem_16417.2.2.1 aux_lem_16417.2.2.2.1

theorem aux_lem_29684 : weierstrassNumberFieldFinrankDef_57 :=
  aux_lem_21581 aux_lem_16622 aux_lem_26786.2.2.2.1 aux_lem_12242
    aux_sym_6140 (aux_lem_25448 aux_lem_4624)

theorem aux_lem_3446 : weierstrassNumberFieldDef_4 :=
  aux_lem_29453 aux_lem_12242 aux_sym_6140

theorem aux_lem_9473 : weierstrassNumberFieldRingHomDef_2 :=
  aux_lem_14051 aux_lem_25789 aux_lem_15430 aux_sym_3441
    aux_lem_4624 aux_lem_16417.2.1 aux_lem_16417.2.2.1 aux_lem_16417.2.2.2.1
    aux_lem_16417.2.2.2.2.1 aux_lem_16417.2.2.2.2.2.1 aux_lem_5317 aux_lem_8941
    aux_lem_26786.1 aux_lem_26786.2.1 aux_lem_26786.2.2.2.1 aux_lem_16417.2.2.2.2.2.2 aux_lem_28315
    aux_lem_1193 aux_lem_33229 aux_lem_25532
    aux_lem_14585 aux_lem_19001 aux_lem_23351

theorem aux_lem_25169 : weierstrassNumberFieldPrimeDef_17 :=
  aux_lem_11177 aux_lem_25789 aux_lem_15430 aux_lem_16417.2.1
    aux_lem_16417.2.2.1 aux_lem_16417.2.2.2.1 aux_lem_16417.2.2.2.2.1 aux_lem_16417.2.2.2.2.2.1
    aux_lem_5317 aux_lem_8941 aux_lem_26786.1 aux_lem_26786.2.1 aux_lem_26786.2.2.2.1
    aux_lem_16417.2.2.2.2.2.2 aux_lem_28315 aux_lem_1193
    aux_lem_33229 aux_lem_25532 aux_lem_14585
    aux_lem_19001 aux_lem_23351

end AuxNs3019
