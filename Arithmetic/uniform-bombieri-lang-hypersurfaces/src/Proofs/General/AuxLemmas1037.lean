module

public import Proofs.General.AuxLemmas1039
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassComplexDist
public import Proofs.Weierstrass.WeierstrassComplexAnalyticEq2
public import Proofs.General.AuxLemmas640
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq5
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq4
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq5
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq8
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankLt3

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157

theorem aux_lem_31418 : weierstrassComplexNormDef_2 :=
  aux_lem_9662 aux_lem_28191

theorem aux_lem_4549 : auxDef_13143 :=
  aux_lem_5268 aux_lem_27199

theorem aux_lem_20414 : auxDef_4149 := fun hU =>
  (aux_lem_32810 fun ε hε hε' d =>
    let ⟨A, hA⟩ := hU ε hε d
    ⟨A, aux_lem_12766 d ε A hε hε' hA aux_lem_4549 aux_lem_25118
      aux_lem_31070⟩).2

theorem aux_lem_1626 : auxDef_3197 :=
  aux_lem_31714 aux_lem_12242 aux_sym_6140 aux_lem_31418

theorem aux_lem_32350 : auxDef_9318 :=
  aux_lem_13645 aux_lem_12242 aux_sym_6140 aux_lem_31418
    aux_lem_12766 aux_lem_4549 aux_lem_25118 aux_lem_31070

theorem aux_lem_7750 : auxDef_13131 :=
  aux_lem_11036 aux_lem_32350

theorem aux_lem_13341 : auxDef_13787 :=
  aux_lem_24702 aux_lem_12242 aux_sym_6140 aux_lem_31418
    aux_lem_25427 aux_lem_9874 aux_sym_1092 aux_sym_10130

theorem aux_lem_2480 : weierstrassNumberFieldPrimeDef_12 :=
  aux_lem_11888 aux_lem_12242 aux_sym_6140 aux_lem_31418

theorem aux_lem_15557 : auxDef_13545 :=
  aux_lem_26381 aux_lem_12242 aux_sym_6140 aux_lem_31418
    aux_lem_20414

theorem aux_lem_2699 : auxDef_2453 :=
  aux_lem_27793 aux_lem_12242 aux_sym_6140 aux_lem_31418
    aux_lem_17153

end AuxNs3019.AuxNs4284
