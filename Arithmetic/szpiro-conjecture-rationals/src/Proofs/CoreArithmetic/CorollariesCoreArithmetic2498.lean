module
public import Proofs.WittSubspace.CorollariesDetLogNorm
public import Proofs.AbelianHeights.CorollariesAbsLePred108
public import Proofs.AbelianHeights.CorollariesAbelianHeights656

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_2498 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218) (hC : IsCoprimeNeZeroPred2)
    (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) : IsLogPrimeInjExistsPred :=
  witt_subspace_prop_lem_928 hH hF hC hA hI val_fld_5152 val_fld_3162 hN (witt_subspace_prop_lem_200 hU hL hP)

theorem core_arithmetic_prop_lem_1712 (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662)
    (h2 : IsAbelianHeightsEqPred736) (hB : IsAbelianHeightsEqPred840) :
    IsPrimeNeZeroPred18 ∧ IsPadicValPrimeNeZeroPred2 ∧ IsPrimeNeZeroPred :=
  hB h0 (h1 h0) (h2 h0)

theorem core_arithmetic_prop_lem_1540 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218) (hC : IsCoprimeNeZeroPred2)
    (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hE : IsWittSubspaceEqPred516)
    (h_exp_le_hyp_114 : IsWittSubspaceEqPred152) : IsWittSubspaceEqPred10 :=
  have h_step_hyp_52250 := core_arithmetic_prop_lem_1712 h0 h1 h2 hB
  witt_subspace_prop_lem_906 hH (h_step_hyp_44120 hH.1 hF hC hA)
    (core_arithmetic_prop_lem_2498 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP) h_step_hyp_52250.1 h_step_hyp_52250.2.1 h_step_hyp_52250.2.2 hS
    hE h_exp_le_hyp_114

theorem core_arithmetic_prop_lem_2774 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218) (hC : IsCoprimeNeZeroPred2)
    (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hE : IsWittSubspaceEqPred516)
    (h_exp_le_hyp_114 : IsWittSubspaceEqPred152) (hD : IsWittSubspaceEqPred616) : IsWittSubspaceEqPred1450 :=
  witt_subspace_prop_lem_446
    (core_arithmetic_prop_lem_1540 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP h_step_hyp_44120 h0 h1 h2 hB hS hE h_exp_le_hyp_114) hD

theorem core_arithmetic_prop_lem_3158 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218) (hC : IsCoprimeNeZeroPred2)
    (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hT : IsWittSubspaceEqPred1226)
    (h_step_hyp_21286 : IsWittSubspaceNeZeroPred) (h_step_hyp_24732 : IsWittSubspaceExistsPred230) (zmodZmodDef_176 : IsWittSubspaceEqPred1094) :
    IsWittSubspaceEqPred1042 :=
  have h_step_hyp_52250 := core_arithmetic_prop_lem_1712 h0 h1 h2 hB
  witt_subspace_prop_lem_1016 hH (h_step_hyp_44120 hH.1 hF hC hA)
    (core_arithmetic_prop_lem_2498 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP) h_step_hyp_52250.1 h_step_hyp_52250.2.1 h_step_hyp_52250.2.2 hS
    hT h_step_hyp_21286 h_step_hyp_24732 zmodZmodDef_176

theorem core_arithmetic_prop_lem_1060 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218)
    (hC : IsCoprimeNeZeroPred2) (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hT : IsWittSubspaceEqPred1226)
    (h_step_hyp_21286 : IsWittSubspaceNeZeroPred) (h_step_hyp_24732 : IsWittSubspaceExistsPred230) (zmodZmodDef_176 : IsWittSubspaceEqPred1094)
    (h_eq_hyp_3940 : IsWittSubspaceEqPred194) : IsWittSubspaceEqPred1326 :=
  witt_subspace_prop_lem_570
    (core_arithmetic_prop_lem_3158 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP h_step_hyp_44120 h0 h1 h2 hB hS
      hT h_step_hyp_21286 h_step_hyp_24732 zmodZmodDef_176) hF h_eq_hyp_3940

theorem core_arithmetic_prop_lem_3814 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218)
    (hC : IsCoprimeNeZeroPred2) (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hE : IsWittSubspaceEqPred516)
    (h_exp_le_hyp_114 : IsWittSubspaceEqPred152) (hT : IsWittSubspaceEqPred1226)
    (h_step_hyp_21286 : IsWittSubspaceNeZeroPred) (h_step_hyp_24732 : IsWittSubspaceExistsPred230) (zmodZmodDef_176 : IsWittSubspaceEqPred1094)
    (h_eq_hyp_3940 : IsWittSubspaceEqPred194) (hInt : IsWittSubspaceEqPred734) : IsWittSubspaceEqPred918 :=
  witt_subspace_prop_lem_30 hH (h_step_hyp_44120 hH.1 hF hC hA)
    (core_arithmetic_prop_lem_1540 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP h_step_hyp_44120 h0 h1 h2 hB hS hE h_exp_le_hyp_114)
    (core_arithmetic_prop_lem_1060 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP h_step_hyp_44120 h0 h1 h2 hB hS
      hT h_step_hyp_21286 h_step_hyp_24732 zmodZmodDef_176 h_eq_hyp_3940) hInt

theorem core_arithmetic_prop_lem_608 (hH : IsWittSubspaceEqPred1198) (hF : IsWittSubspaceExistsPred218)
    (hC : IsCoprimeNeZeroPred2) (hA : IsMvpolyPolyLogExistsPred22) (hI : IsMvpolyPolyLinIndepNeZeroPred) (val_fld_5152 : IsWittSubspaceEqPred256)
    (val_fld_3162 : IsDetPrimeNeZeroPred) (hN : IsPrimeCoprimeExistsPred10) (hU : IsWittSubspaceEqPred834)
    (hL : IsWittSubspaceEqPred1392) (hP : IsWittSubspaceEqPred618) (h_step_hyp_44120 : IsWittSubspaceEqPred1144)
    (h0 : AbelianHeightsStruct82) (h1 : IsAbelianHeightsEqPred662) (h2 : IsAbelianHeightsEqPred736)
    (hB : IsAbelianHeightsEqPred840) (hS : IsWittSubspaceEqPred1270) (hE : IsWittSubspaceEqPred516)
    (h_exp_le_hyp_114 : IsWittSubspaceEqPred152) (hSM : IsAbelianHeightsEqPred92) (hM : IsAbelianHeightsNeZeroPred84)
    (hV : IsAbelianHeightsExistsPred178) (h_step_hyp_49488 : IsLogHeightAbsExistsPred)
    (hMin : IsAbelianHeightsEqPred116) : IsAbelianHeightsEqPred482 :=
  abelian_heights_prop_lem_544
    (core_arithmetic_prop_lem_1540 hH hF hC hA hI val_fld_5152 val_fld_3162 hN hU hL hP h_step_hyp_44120 h0 h1 h2 hB hS hE h_exp_le_hyp_114)
    hSM hM hV hH h_step_hyp_49488 hMin

end Corollaries
