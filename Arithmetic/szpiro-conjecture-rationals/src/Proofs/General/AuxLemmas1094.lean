module
public import Proofs.Topology.DetPrimeFilter
public import Proofs.Weierstrass.WeierstrassValuationExp
public import Proofs.Weierstrass.WeierstrassFilterLog

@[expose] public section

namespace AuxNs3019

theorem aux_lem_21214 (hH : auxDef_10552) (hF : auxDef_9523) (hC : auxDef_9383)
    (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) : primeLogFinsetDef_5 :=
  aux_lem_30383 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN (aux_lem_6899 hU hL hP)

theorem aux_lem_14556 (h0 : valuationDef_8) (h1 : auxDef_7770)
    (h2 : auxDef_8775) (hB : auxDef_10252) :
    primeDef_98 ∧ primeDef_88 ∧ primeDef_7 :=
  hB h0 (h1 h0) (h2 h0)

theorem aux_lem_13104 (hH : auxDef_10552) (hF : auxDef_9523) (hC : auxDef_9383)
    (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hE : auxDef_4360)
    (h_step_42058 : auxDef_1506) : auxDef_347 :=
  have h_step_46249 := aux_lem_14556 h0 h1 h2 hB
  aux_lem_29637 hH (h_step_38974 hH.1 hF hC hA)
    (aux_lem_21214 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP) h_step_46249.1 h_step_46249.2.1 h_step_46249.2.2 hS
    hE h_step_42058

theorem aux_lem_23675 (hH : auxDef_10552) (hF : auxDef_9523) (hC : auxDef_9383)
    (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hE : auxDef_4360)
    (h_step_42058 : auxDef_1506) (hD : auxDef_5262) : auxDef_12907 :=
  aux_lem_14843
    (aux_lem_13104 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP h_step_38974 h0 h1 h2 hB hS hE h_step_42058) hD

theorem aux_lem_26911 (hH : auxDef_10552) (hF : auxDef_9523) (hC : auxDef_9383)
    (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hT : auxDef_10984)
    (h_step_18817 : auxDef_452) (h_step_21885 : auxDef_10018) (aux_sym_6767 : auxDef_9731) :
    auxDef_9215 :=
  have h_step_46249 := aux_lem_14556 h0 h1 h2 hB
  aux_lem_32973 hH (h_step_38974 hH.1 hF hC hA)
    (aux_lem_21214 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP) h_step_46249.1 h_step_46249.2.1 h_step_46249.2.2 hS
    hT h_step_18817 h_step_21885 aux_sym_6767

theorem aux_lem_8980 (hH : auxDef_10552) (hF : auxDef_9523)
    (hC : auxDef_9383) (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hT : auxDef_10984)
    (h_step_18817 : auxDef_452) (h_step_21885 : auxDef_10018) (aux_sym_6767 : auxDef_9731)
    (h_step_22293 : auxDef_1814) : auxDef_11814 :=
  aux_lem_19032
    (aux_lem_26911 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP h_step_38974 h0 h1 h2 hB hS
      hT h_step_18817 h_step_21885 aux_sym_6767) hF h_step_22293

theorem aux_lem_32318 (hH : auxDef_10552) (hF : auxDef_9523)
    (hC : auxDef_9383) (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hE : auxDef_4360)
    (h_step_42058 : auxDef_1506) (hT : auxDef_10984)
    (h_step_18817 : auxDef_452) (h_step_21885 : auxDef_10018) (aux_sym_6767 : auxDef_9731)
    (h_step_22293 : auxDef_1814) (hInt : auxDef_6269) : auxDef_8177 :=
  aux_lem_988 hH (h_step_38974 hH.1 hF hC hA)
    (aux_lem_13104 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP h_step_38974 h0 h1 h2 hB hS hE h_step_42058)
    (aux_lem_8980 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP h_step_38974 h0 h1 h2 hB hS
      hT h_step_18817 h_step_21885 aux_sym_6767 h_step_22293) hInt

theorem aux_lem_5065 (hH : auxDef_10552) (hF : auxDef_9523)
    (hC : auxDef_9383) (hA : normLogDef_5) (hI : mvpolyLinIndepDef) (aux_sym_8433 : auxDef_2275)
    (aux_sym_5308 : detPrimeDef) (hN : primeDef_149) (hU : auxDef_7285)
    (hL : auxDef_12500) (hP : auxDef_5301) (h_step_38974 : auxDef_10107)
    (h0 : valuationDef_8) (h1 : auxDef_7770) (h2 : auxDef_8775)
    (hB : auxDef_10252) (hS : auxDef_11344) (hE : auxDef_4360)
    (h_step_42058 : auxDef_1506) (hSM : auxDef_1182) (hM : weierstrassDef_67)
    (hV : weierstrassDef_46) (h_step_43811 : auxDef_4639)
    (hMin : auxDef_1507) : auxDef_5594 :=
  aux_lem_24523
    (aux_lem_13104 hH hF hC hA hI aux_sym_8433 aux_sym_5308 hN hU hL hP h_step_38974 h0 h1 h2 hB hS hE h_step_42058)
    hSM hM hV hH h_step_43811 hMin

end AuxNs3019
