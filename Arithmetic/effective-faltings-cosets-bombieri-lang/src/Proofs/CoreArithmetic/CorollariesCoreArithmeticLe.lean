module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart3
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic2986
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart7
public import Proofs.AbelianHeights.CorollariesAbelianHeights428
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart6

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_le_lem_4486 :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → IsAbsNeZeroPred52 ε K :=
  fun ε K hε hε' hK h ↦ core_arithmetic_eq_lem_23686 ε K hε hε' hK abelian_heights_eq_lem_238
    (core_arithmetic_ne_zero_lem_244 ε K hε hε' hK (core_arithmetic_lt_lem_694 ε K h))

private theorem core_arithmetic_eq_lem_13140 : AbelianHeightsStruct40 :=
  core_arithmetic_prop_lem_1656 abelian_heights_eq_lem_2600 abelian_heights_exists_lem_32 abelian_heights_eq_lem_2426
    prime_spectrum_eq_lem_20 abelian_heights_eq_lem_1602 abelian_heights_lt_lem_120

private theorem core_arithmetic_eq_lem_3458 : AbelianHeightsStruct156 :=
  core_arithmetic_prop_lem_1746 convex_measure_eq_lem_174 convex_measure_lt_lem_344 finrank_lt_lem_108

theorem core_arithmetic_eq_lem_25118 (h : IsCoreArithmeticEqPred2482) : IsCoreArithmeticEqPred2698 :=
  h core_arithmetic_lt_lem_694 core_arithmetic_ne_zero_lem_648

theorem core_arithmetic_eq_lem_23694 (h : IsCoreArithmeticEqPred354) : IsCoreArithmeticEqPred2380 :=
  h core_arithmetic_lt_lem_694 core_arithmetic_ne_zero_lem_244

theorem core_arithmetic_eq_lem_8074 (h : IsCoreArithmeticEqPred2140) : IsCoreArithmeticEqPred632 :=
  h core_arithmetic_lt_lem_694 core_arithmetic_ne_zero_lem_244 abelian_heights_eq_lem_238 core_arithmetic_eq_lem_23686

theorem core_arithmetic_prop_lem_488 (h_step_hyp_20206 : IsCoreArithmeticEqPred2140) (h : IsCoreArithmeticEqPred1684) :
    IsCoreArithmeticEqPred318 :=
  (h (core_arithmetic_eq_lem_8074 h_step_hyp_20206)).1

theorem core_arithmetic_prop_lem_2750 (h_step_hyp_20206 : IsCoreArithmeticEqPred2140) (h : IsCoreArithmeticEqPred1684) :
    IsCoreArithmeticEqPred2710 :=
  (h (core_arithmetic_eq_lem_8074 h_step_hyp_20206)).2

theorem core_arithmetic_eq_lem_6908 (h : IsCoreArithmeticEqPred2818) : IsCoreArithmeticEqPred230 :=
  h core_arithmetic_eq_lem_914

theorem core_arithmetic_eq_lem_25666 (h : IsCoreArithmeticLePred116) : IsCoreArithmeticEqPred1724 :=
  h (core_arithmetic_prop_lem_2062 cont_eq_lem_318 abelian_heights_eq_lem_758)
    (core_arithmetic_prop_lem_2072 abelian_heights_exists_lem_160 abelian_heights_eq_lem_968) core_arithmetic_le_lem_4486

theorem core_arithmetic_prop_lem_1240 (hDiv : IsCardLePred130) (h_step_hyp_20206 : IsCoreArithmeticEqPred2140)
    (h : IsCoreArithmeticEqPred2184) : IsCoreArithmeticEqPred2610 :=
  h hDiv (core_arithmetic_eq_lem_8074 h_step_hyp_20206)

theorem core_arithmetic_eq_lem_25156 (h : IsCoreArithmeticEqPred346) : IsCoreArithmeticEqPred1410 :=
  h abelian_heights_eq_lem_1248 (abelian_heights_exists_lem_32 abelian_heights_eq_lem_2600) abelian_heights_eq_lem_2426
    prime_spectrum_eq_lem_20

theorem core_arithmetic_prop_lem_372 (h : IsCoreArithmeticEqPred170) :
    IsCoreArithmeticEqPred2044 :=
  h abelian_heights_le_lem_116 (abelian_heights_exists_lem_32 abelian_heights_eq_lem_2600) abelian_heights_eq_lem_2426
    prime_spectrum_eq_lem_20

theorem core_arithmetic_eq_lem_13840 (h : IsCoreArithmeticEqPred2716) : IsCoreArithmeticEqPred1180 :=
  h core_arithmetic_eq_lem_13140 core_arithmetic_eq_lem_3458

theorem core_arithmetic_prop_lem_2842 (h : IsCoreArithmeticEqPred1798) :
    IsCoreArithmeticEqPred634 :=
  h core_arithmetic_eq_lem_13140 core_arithmetic_eq_lem_3458

theorem core_arithmetic_prop_lem_1896 (h_step_hyp_44748 : IsCoreArithmeticEqPred346)
    (h : IsCoreArithmeticEqPred2814) : IsCoreArithmeticEqPred2658 :=
  fun A hA ↦ h A (core_arithmetic_eq_lem_25156 h_step_hyp_44748 A hA).2

theorem core_arithmetic_prop_lem_3486 (h_step_hyp_32798 : IsNormNeZeroPred) (h_step_hyp_59878 : IsAbelianHeightsEqPred274)
    (h : IsAbelianHeightsEqPred832) : IsAbelianHeightsEqPred698 :=
  h (h_step_hyp_59878 coprime_eq_lem_24 core_arithmetic_eq_lem_21300 h_step_hyp_32798)

end Corollaries
