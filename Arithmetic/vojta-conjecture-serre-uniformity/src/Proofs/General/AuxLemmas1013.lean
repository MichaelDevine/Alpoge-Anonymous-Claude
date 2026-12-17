module
public import Proofs.General.AuxLemmas1052
public import Proofs.Matrix.MatrixLinIndepLinearMapEq
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassComplexDist
public import Proofs.Weierstrass.WeierstrassComplexAnalyticEq2

@[expose] public section

namespace AuxNs3019

theorem aux_lem_31418 : weierstrassComplexNormDef_2 :=
  aux_lem_9662 aux_lem_28191

theorem aux_lem_4624 : weierstrassNumberFieldZmodDef :=
  have hu := aux_lem_12242
  have hf := aux_sym_6140
  have hg := aux_lem_29161 hf
  have hn := aux_lem_6794 hf
  have hb := aux_lem_8649 hu
    (aux_lem_16008 hg hn aux_lem_24228) aux_lem_19896
    aux_lem_31418
  have hc := aux_lem_16819 hb
    (aux_lem_8585 hu hg hn aux_lem_23870)
  aux_lem_887 aux_lem_33330
    (aux_lem_24543 aux_lem_17281) aux_lem_32284 hc

end AuxNs3019
