module
public import Proofs.NumberField.NumberFieldComputableCard
public import Proofs.General.AuxLemmas434
public import Proofs.General.AuxLemmas488
public import Proofs.Weierstrass.WeierstrassCoprimeComplex
public import Proofs.Weierstrass.WeierstrassPrimeCoprimeEq

@[expose] public section

namespace AuxNs3019

open aux_sym_4157

private theorem aux_lem_21691 :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAtInternal ε K → weierstrassDef_56 ε K :=
  fun ε K hε hε' hK h ↦ aux_sym_10130 ε K hε hε' hK aux_sym_1092
    (aux_lem_9874 ε K hε hε' hK (aux_lem_25427 ε K h))

private theorem aux_lem_17000 : weierstrassNumberFieldLogDef_2 :=
  aux_lem_14076 aux_lem_27199 aux_lem_5268 aux_lem_25118
    aux_lem_31070 aux_lem_16221 aux_lem_24396

private theorem aux_lem_4520 : weierstrassNumberFieldLogDef_4 :=
  aux_lem_14822 aux_lem_760 aux_lem_28754 aux_lem_30359

theorem aux_lem_32532 (h : auxDef_11665) : auxDef_12547 :=
  h aux_lem_25427 aux_lem_27756

theorem aux_lem_30617 (h : auxDef_1761) : auxDef_11223 :=
  h aux_lem_25427 aux_lem_9874

theorem aux_lem_10424 (h : auxDef_10177) : auxDef_3017 :=
  h aux_lem_25427 aux_lem_9874 aux_sym_1092 aux_sym_10130

theorem aux_lem_3945 (h_step_17875 : auxDef_10177) (h : auxDef_7875) :
    auxDef_1646 :=
  (h (aux_lem_10424 h_step_17875)).1

theorem aux_lem_23470 (h_step_17875 : auxDef_10177) (h : auxDef_7875) :
    auxDef_12565 :=
  (h (aux_lem_10424 h_step_17875)).2

theorem aux_lem_8847 (h : auxDef_13118) : auxDef_1203 :=
  h aux_lem_1335

theorem aux_lem_33297 (h : auxDef_3587) : auxDef_8006 :=
  h (aux_lem_17259 aux_lem_26338 aux_lem_7762)
    (aux_lem_17353 aux_lem_28191 aux_lem_9662) aux_lem_21691

theorem aux_lem_10566 (hDiv : cardDef_145) (h_step_17875 : auxDef_10177)
    (h : auxDef_10316) : auxDef_12216 :=
  h hDiv (aux_lem_10424 h_step_17875)

theorem aux_sym_10743 (h : auxDef_1712) : auxDef_6668 :=
  h aux_lem_12766 (aux_lem_5268 aux_lem_27199) aux_lem_25118
    aux_lem_31070

theorem aux_lem_2858 (h : auxDef_894) :
    auxDef_9709 :=
  h aux_lem_3099 (aux_lem_5268 aux_lem_27199) aux_lem_25118
    aux_lem_31070

theorem aux_lem_17890 (h : auxDef_12589) : auxDef_5566 :=
  h aux_lem_17000 aux_lem_4520

theorem aux_lem_24379 (h : auxDef_8363) :
    auxDef_3045 :=
  h aux_lem_17000 aux_lem_4520

theorem aux_lem_16010 (h_step_39504 : auxDef_1712)
    (h : auxDef_13046) : auxDef_12388 :=
  fun A hA ↦ h A (aux_sym_10743 h_step_39504 A hA).2

theorem aux_lem_29691 (h_step_28906 : weierstrassComplexNormDef) (h_step_53000 : auxDef_3498)
    (h : auxDef_10062) : auxDef_8172 :=
  h (h_step_53000 aux_lem_14634 aux_lem_27526 h_step_28906)

end AuxNs3019
