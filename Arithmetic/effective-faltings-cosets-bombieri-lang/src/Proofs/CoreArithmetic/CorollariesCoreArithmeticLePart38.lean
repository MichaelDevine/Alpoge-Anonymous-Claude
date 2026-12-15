module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_le_lem_4322 (h_step_hyp_34918 : IsPolynomialRingsLePred24) (habc : IsAbelianHeightsExistsPred226) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ NaturalInequalityAt ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, h_step_hyp_34918 ε K (max K 1) (le_max_left K 1) hK⟩

theorem core_arithmetic_prop_lem_922 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (habc : IsAbelianHeightsExistsPred226) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, IsAbsNeZeroPred16 ε K :=
  (habc ε hε).imp fun K hK => h_step_hyp_46224 h_step_hyp_31214 ε K hε hK

theorem core_arithmetic_prop_lem_2784 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (h_step_hyp_24078 : IsPolynomialRingsLtPred50) (habc : IsAbelianHeightsExistsPred226) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, IsAbsNeZeroPred48 ε K :=
  (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc ε hε).imp fun K hK => h_step_hyp_24078 h_step_hyp_31214 ε K hε hK

theorem core_arithmetic_prop_lem_3622 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_1710 : IsPolynomialRingsLtPred64) (habc : IsAbelianHeightsExistsPred226) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, IsAbsNeZeroPred2 ε K :=
  (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc ε hε).imp fun K hK => h_step_hyp_1710 h_step_hyp_31214 h_le_hyp_8558 ε K hε hK

theorem core_arithmetic_prop_lem_3810 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (h_step_hyp_24078 : IsPolynomialRingsLtPred50) (h_step_hyp_7690 : IsPolynomialRingsExistsPred18) : IsCoreArithmeticEqPred594 := fun habc =>
  h_step_hyp_7690 (core_arithmetic_prop_lem_2784 h_step_hyp_31214 h_step_hyp_46224 h_step_hyp_24078 habc)

theorem core_arithmetic_prop_lem_766 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (h_step_hyp_24078 : IsPolynomialRingsLtPred50) (h_step_hyp_28644 : IsPolynomialRingsExistsPred152) : IsCoreArithmeticEqPred1794 := fun habc =>
  h_step_hyp_28644 (core_arithmetic_prop_lem_2784 h_step_hyp_31214 h_step_hyp_46224 h_step_hyp_24078 habc (1 / 11) (by norm_num))

theorem core_arithmetic_prop_lem_2700 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_24078 : IsPolynomialRingsLtPred50)
    (h_step_hyp_19132 : IsPolynomialRingsExistsPred338) : IsCoreArithmeticEqPred1520 := fun habc =>
  h_step_hyp_19132 (core_arithmetic_prop_lem_2784 h_step_hyp_31214 h_step_hyp_46224 h_step_hyp_24078 habc)

theorem core_arithmetic_prop_lem_1944 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_le_hyp_930 : IsPolynomialRingsLePred110) (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_1710 : IsPolynomialRingsLtPred64)
    (h_step_hyp_10904 : IsPolynomialRingsExistsPred62) : IsCoreArithmeticEqPred800 := fun habc =>
  h_step_hyp_10904 h_le_hyp_930
    (core_arithmetic_prop_lem_3622 h_step_hyp_31214 h_le_hyp_8558 h_step_hyp_46224 h_step_hyp_1710 habc (1 / 83) (by norm_num))

theorem core_arithmetic_prop_lem_2708 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_le_hyp_930 : IsPolynomialRingsLePred110) (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_1710 : IsPolynomialRingsLtPred64)
    (h_step_hyp_10904 : IsPolynomialRingsExistsPred62) (h_step_hyp_62374 : IsPolynomialRingsEqPred842) :
    IsCoreArithmeticEqPred2552 := fun habc =>
  h_step_hyp_62374 (core_arithmetic_prop_lem_1944 h_step_hyp_31214 h_le_hyp_8558 h_le_hyp_930 h_step_hyp_46224 h_step_hyp_1710 h_step_hyp_10904 habc)

theorem core_arithmetic_prop_lem_578 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_1710 : IsPolynomialRingsLtPred64)
    (h_step_hyp_29974 : IsPolynomialRingsExistsPred274) : IsCoreArithmeticEqPred672 := fun habc =>
  h_step_hyp_29974 (core_arithmetic_prop_lem_3622 h_step_hyp_31214 h_le_hyp_8558 h_step_hyp_46224 h_step_hyp_1710 habc (1 / 6) (by norm_num))

theorem core_arithmetic_prop_lem_1710 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_44092 : IsPolynomialRingsEqPred168)
    (h_step_hyp_15348 : IsPolynomialRingsExistsPred104) : IsCoreArithmeticEqPred1160 := fun habc =>
  h_step_hyp_15348 ((habc (1 / 2) (by norm_num)).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 K hK)

theorem core_arithmetic_prop_lem_2688 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_3428 : IsPrimeNeZeroPred6)
    (h_step_hyp_21698 : IsPolyCoeffNatDegExistsPred14) (h_step_hyp_38554 : IsPolynomialRingsNeZeroPred28)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred46)
    (h_step_hyp_15420 : IsPolynomialRingsExistsPred432) : IsCoreArithmeticEqPred886 := fun habc =>
  h_step_hyp_15420 h_step_hyp_21698 h_step_hyp_38554 fun ε hε =>
    (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc ε hε).imp fun K hK =>
      h_step_hyp_44092 h_step_hyp_31214 h_step_hyp_3428 ε K hε hK

theorem core_arithmetic_prop_lem_2098 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_3428 : IsPrimeNeZeroPred6)
    (h_step_hyp_44092 : IsPolynomialRingsLtPred118) (h_step_hyp_61388 : IsPolynomialRingsExistsPred44) : IsCoreArithmeticEqPred518 :=
  fun habc => h_step_hyp_61388 ⟨1, (habc 1 one_pos).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 h_step_hyp_3428 1 K one_pos hK⟩

theorem core_arithmetic_prop_lem_3058 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_34918 : IsPolynomialRingsLePred24) (h_step_hyp_396 : IsPrimeNePred8) (h_step_hyp_44092 : IsPolynomialRingsLePred178)
    (h_eq_hyp_3940 : IsPolynomialRingsExistsPred262) (h_step_hyp_30920 : IsPolynomialRingsLePred100) : IsCoreArithmeticEqPred554 :=
  fun habc => h_step_hyp_30920 h_step_hyp_396 <| h_eq_hyp_3940 fun ε hε =>
    (core_arithmetic_le_lem_4322 h_step_hyp_34918 habc ε hε).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 h_le_hyp_8558 ε K hε hK.1 hK.2

theorem core_arithmetic_prop_lem_2206 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_44092 : IsPolynomialRingsEqPred1376) (h_step_hyp_53136 : IsPolynomialRingsExistsPred240) : IsCoreArithmeticEqPred582 :=
  fun habc => h_step_hyp_53136 ((habc (1 / 6) (by norm_num)).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 h_le_hyp_8558 K hK)

theorem core_arithmetic_prop_lem_1012 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (h_step_hyp_44092 : IsPolynomialRingsLtPred42) (h_step_hyp_36292 : IsPolynomialRingsExistsPred492) : IsCoreArithmeticEqPred1918 :=
  fun habc => h_step_hyp_36292 fun ε hε =>
    (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc ε hε).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 ε K hε hK

theorem core_arithmetic_prop_lem_490 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred42)
    (h_step_hyp_36292 : IsPolynomialRingsExistsPred492) (h_step_hyp_53136 : IsPolynomialRingsEqPred1088) :
    IsCoreArithmeticEqPred408 := fun habc =>
  h_step_hyp_53136 h_le_hyp_8558 (core_arithmetic_prop_lem_1012 h_step_hyp_31214 h_step_hyp_46224 h_step_hyp_44092 h_step_hyp_36292 habc)

theorem core_arithmetic_prop_lem_3576 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_3428 : IsPrimeNeZeroPred6) (h_step_hyp_46224 : IsPolynomialRingsLtPred138)
    (h_step_hyp_44092 : IsPolynomialRingsLtPred72) (h_step_hyp_53136 : IsPolynomialRingsExistsPred122) :
    IsCoreArithmeticEqPred68 := fun habc =>
  h_step_hyp_53136 h_le_hyp_8558 <| (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc (1 / 4) (by norm_num)).imp
    fun K hK => h_step_hyp_44092 h_step_hyp_31214 h_step_hyp_3428 (1 / 4) K (by norm_num) hK

theorem core_arithmetic_prop_lem_3050 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_61700 : IsPolynomialRingsEqPred1368)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred74)
    (h_step_hyp_30528 : IsPolynomialRingsExistsPred350) : IsCoreArithmeticEqPred2332 := fun habc =>
  h_step_hyp_30528 fun ε hε =>
    (core_arithmetic_prop_lem_922 h_step_hyp_31214 h_step_hyp_46224 habc ε hε).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 h_step_hyp_61700 ε K hε hK

theorem core_arithmetic_prop_lem_694 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_61700 : IsPolynomialRingsEqPred1368) (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred74)
    (h_step_hyp_30528 : IsPolynomialRingsExistsPred350) (h_step_hyp_53136 : IsPolynomialRingsEqPred1652) :
    IsCoreArithmeticEqPred1656 := fun habc =>
  h_step_hyp_53136 h_le_hyp_8558 (core_arithmetic_prop_lem_3050 h_step_hyp_31214 h_step_hyp_61700 h_step_hyp_46224 h_step_hyp_44092 h_step_hyp_30528 habc)

theorem core_arithmetic_prop_lem_3890 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_le_hyp_8558 : IsPolynomialRingsLePred86)
    (h_step_hyp_61700 : IsPolynomialRingsEqPred1368) (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred74)
    (h_step_hyp_30528 : IsPolynomialRingsExistsPred350) (h_step_hyp_396 : IsPolynomialRingsEqPred1074) :
    IsCoreArithmeticEqPred1478 := fun habc =>
  h_step_hyp_396 h_le_hyp_8558 (core_arithmetic_prop_lem_3050 h_step_hyp_31214 h_step_hyp_61700 h_step_hyp_46224 h_step_hyp_44092 h_step_hyp_30528 habc)

theorem core_arithmetic_prop_lem_1524 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_44092 : IsPolynomialRingsEqPred1640)
    (h_step_hyp_19508 : IsPolynomialRingsExistsPred134) : IsCoreArithmeticEqPred2436 := fun habc =>
  h_step_hyp_19508 ((habc (1 / 17) (by norm_num)).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 K hK)

theorem core_arithmetic_prop_lem_2706 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_34918 : IsPolynomialRingsLePred24)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLePred148)
    (h_step_hyp_5380 : IsPolynomialRingsExistsPred448) : IsCoreArithmeticEqPred2888 := fun habc => by
  obtain ⟨K, hK1, hK⟩ := core_arithmetic_le_lem_4322 h_step_hyp_34918 habc (1 / 4) (by norm_num)
  exact h_step_hyp_5380 ⟨K, by linarith,
    h_step_hyp_44092 h_step_hyp_31214 (1 / 4) K (by norm_num) hK1 (h_step_hyp_46224 h_step_hyp_31214 (1 / 4) K (by norm_num) hK)⟩

theorem core_arithmetic_prop_lem_1494 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_34918 : IsPolynomialRingsLePred24)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLePred148)
    (h_step_hyp_5380 : IsPolynomialRingsExistsPred448) (h_step_hyp_1500 : IsPolynomialRingsEqPred132) :
    IsCoreArithmeticEqPred1936 := fun habc =>
  h_step_hyp_1500 (core_arithmetic_prop_lem_2706 h_step_hyp_31214 h_step_hyp_34918 h_step_hyp_46224 h_step_hyp_44092 h_step_hyp_5380 habc)

theorem core_arithmetic_prop_lem_3306 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_44092 : IsPolynomialRingsLtPred134)
    (h_step_hyp_8760 : IsPolynomialRingsExistsPred422) : IsCoreArithmeticEqPred1846 := fun habc =>
  h_step_hyp_8760 fun ε hε => (habc ε hε).imp fun K hK => h_step_hyp_44092 h_step_hyp_31214 ε K hε hK

theorem core_arithmetic_prop_lem_240 (h_step_hyp_3428 : IsPrimeNeZeroPred6)
    (h_step_hyp_44092 : IsPolynomialRingsLtPred66) (h_step_hyp_40010 : IsPolynomialRingsExistsPred206) : IsCoreArithmeticEqPred1198 :=
  fun habc => h_step_hyp_40010 <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, h_step_hyp_44092 h_step_hyp_3428 1 K one_pos hK⟩

theorem core_arithmetic_prop_lem_3042 (h_step_hyp_31214 : IsPolynomialRingsNeZeroPred26) (h_step_hyp_38386 : IsCardExistsPred98)
    (h_step_hyp_46224 : IsPolynomialRingsLtPred138) (h_step_hyp_44092 : IsPolynomialRingsLtPred42)
    (h_step_hyp_36292 : IsPolynomialRingsExistsPred492) (h_step_hyp_31446 : IsPolynomialRingsEqPred92) : IsCoreArithmeticEqPred2696 :=
  fun habc =>
    h_step_hyp_31446 h_step_hyp_38386 (core_arithmetic_prop_lem_1012 h_step_hyp_31214 h_step_hyp_46224 h_step_hyp_44092 h_step_hyp_36292 habc)

theorem core_arithmetic_prop_lem_1908 (h_step_hyp_52668 : IsPolynomialRingsEqPred1498) (h_step_hyp_1486 : IsPolynomialRingsEqPred370) :
    IsCoreArithmeticIffPred14 :=
  h_step_hyp_1486 h_step_hyp_52668

end Corollaries
