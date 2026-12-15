module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart2
public import Proofs.CoreArithmetic.ExplicitInequalitiesTendstoAbsExists

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_prop_lem_3940 {c : ℕ → ℕ → ℕ} (hc : IsProdLePred26 c)
    (h_eq_hyp_8100 : CombinatoricsGraphNs452) (h_step_hyp_8990 : CoreArithmeticNs1204) (h_ideal_hyp_96 : CoreArithmeticNs3572)
    (h_step_hyp_51840 : CombinatoricsGraphNs886) (h_step_hyp_12804 : IsCardProdExistsPred4) (h_step_hyp_16146 : CoreArithmeticNs838)
    (h_step_hyp_47336 : IsCoreArithmeticLePred506) (h_step_hyp_14654 : IsPrimeInjNcardLePred) (hInv : CoreArithmeticNs1774)
    (h_step_hyp_42762 : IsCoreArithmeticEqPred2776) (h_step_hyp_5104 : CombinatoricsGraphNs1026)
    (h_step_hyp_2002 : IsCoreArithmeticIffPred58) (h_step_hyp_49848 : CoreArithmeticNs734) (h_le_hyp_930 : CoreArithmeticNs3524)
    (h_step_hyp_1820 : CoreArithmeticNs2036) (h_step_hyp_4450 : CoreArithmeticNs1200) (h_step_hyp_44400 : IsCoreArithmeticEqPred2606)
    (h_zmod_eq_hyp_14 : CoreArithmeticNs3370) (h_eq_hyp_244 : CoreArithmeticNs1390) (h_step_hyp_9208 : CombinatoricsGraphNs992)
    (h_step_hyp_49582 : CoreArithmeticNs3766) (h_step_hyp_32742 : IsTendstoAbsExistsPred2) :
    IsTendstoAbsExistsPred c := by
  have h_eq_hyp_9188 := h_step_hyp_44400 h_step_hyp_47336
  have h_eq_hyp_508 := h_step_hyp_42762 c (h_step_hyp_16146 c (h_eq_hyp_8100 c hc h_step_hyp_8990 h_ideal_hyp_96 h_step_hyp_51840 h_step_hyp_12804) h_step_hyp_47336 h_step_hyp_14654 hInv)
  have h_eq_hyp_6918 := h_step_hyp_49582 c (h_eq_hyp_244 h_zmod_eq_hyp_14 h_eq_hyp_9188) (h_step_hyp_9208 c h_eq_hyp_508 h_le_hyp_930 h_eq_hyp_9188 hInv)
    (h_step_hyp_4450 h_step_hyp_5104 h_step_hyp_2002 (h_step_hyp_49848 h_le_hyp_930 h_step_hyp_1820))
  intro a A hA hAa
  exact h_step_hyp_32742 (sumDef_616 A) (sumDef_286 c a) fun j N N' h₁ h₂ => h_eq_hyp_6918 a A hA hAa j N N' h₁ h₂

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
