module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticExists

@[expose] public section

namespace Corollaries.ConductorCount

open AbcStatement Corollaries.ConvexMeasureNs782

theorem core_arithmetic_prop_lem_2246 {C₁ C₂ : ℕ → ℕ} (h₁ : IsCardLePred90 C₁)
    (h₂ : IsCardNeZeroPred18 C₂) (h_step_hyp_20848 : IsCardNeZeroPred12) (h_step_hyp_20556 : IsCardLePred104) (cardDef_78 : IsConvexMeasureEqPred52)
    (h_card_hyp_106 : IsPrimeIffPred20) (h_step_hyp_44320 : IsCardAbsSumNeZeroPred) (h_step_hyp_1524 : IsAbsSumNeZeroPred2)
    (h_step_hyp_24732 : IsCardExistsPred106) (h_step_hyp_16146 : IsCoreArithmeticEqPred2850) (h_step_hyp_17772 : IsCoreArithmeticEqPred1108) (h_step_hyp_17548 : IsCoreArithmeticEqPred294)
    (h_eq_hyp_3940 : IsCoreArithmeticEqPred888) : IsCardAbsSumIffPred C₁ C₂ :=
  h_eq_hyp_3940 h_step_hyp_44320 h_step_hyp_1524 cardDef_78 (h_step_hyp_17548 h_step_hyp_24732 h_step_hyp_20556) C₁ C₂
    (h_step_hyp_17772 h_step_hyp_24732 C₁ C₂ (h_step_hyp_16146 h_card_hyp_106 h_step_hyp_20848 C₁ C₂ h₁ h₂))

theorem core_arithmetic_prop_lem_3672 (h₁ : IsCoreArithmeticEqPred480) (h₂ : IsCoreArithmeticEqPred1240)
    (h_step_hyp_45806 : ∀ C₁ C₂, IsCardLePred90 C₁ → IsCardNeZeroPred18 C₂ → IsCardAbsSumIffPred C₁ C₂)
    (h_step_hyp_20848 : IsCardNeZeroPred12) (h_step_hyp_32798 : IsConvexMeasureNePred4) (hCoeff : IsPrimeAbsSumLePred) (h_step_hyp_5954 : IsCoreArithmeticEqPred2204)
    (h_eq_hyp_3940 : IsCoreArithmeticEqPred2808) : IsAbelianHeightsEqPred64 :=
  fun K C hK hC => h_eq_hyp_3940 hCoeff h_step_hyp_32798 _ _ (h₂ K C hK hC) (h_step_hyp_5954 h_step_hyp_20848 _ (h₁ K C hK hC))
    (h_step_hyp_45806 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem core_arithmetic_prop_lem_3584 (h : IsAbelianHeightsEqPred64)
    (h_step_hyp_42394 : IsWittSubspaceNeZeroPred30 primeDef_272) (h_step_hyp_4678 : IsWittSubspaceEqPred1170) :
    IsAbelianHeightsEqPred372 := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC primeDef_272 h_step_hyp_42394 n X hX
  have himage := (h_step_hyp_4678 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (h_step_hyp_4678 X).injOn.ncard_image]
  exact hb

theorem core_arithmetic_eq_lem_2320 (h : IsAbelianHeightsEqPred372) : IsAbelianHeightsEqPred564 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := core_arithmetic_exists_lem_960 hA
  obtain ⟨C, hC⟩ := core_arithmetic_le_lem_1386 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨wittSubspaceDef_334 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem core_arithmetic_prop_lem_150 (h : IsAbelianHeightsEqPred564) (hPos : IsPrimeLtPred8)
    (h_step_hyp_42394 : IsWittSubspaceNeZeroPred30 primeDef_272) (h_step_hyp_53262 : IsCoreArithmeticLtPred50) :
    IsAbelianHeightsEqPred304 :=
  fun hA hC => h_step_hyp_53262 (hPos primeDef_272 h_step_hyp_42394).2 (h hA hC)

end Corollaries.ConductorCount
