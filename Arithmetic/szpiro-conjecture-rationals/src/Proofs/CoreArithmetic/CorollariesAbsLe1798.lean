module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real

theorem abs_le_lem_1798 {ε : ℝ} {K : ℕ} (h : NaturalInequalityAt ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem core_arithmetic_le_lem_1620 (hInt : IsAbelianHeightsEqPred164) (h_eq_hyp_1224 : IsAbelianHeightsLePred30) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) : IsAbsNePred4 (1 / 50) (K 49) := by
  have h_le_hyp_4540 : NaturalInequalityAt (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact h_eq_hyp_1224 _ _ (by norm_num) (by norm_num) (abs_le_lem_1798 h_le_hyp_4540) (hInt _ _ h_le_hyp_4540)

theorem core_arithmetic_prop_lem_2666 (hDiv : IsAbelianHeightsEqPred980) (h_step_hyp_18612 : IsAbelianHeightsEqPred966)
    (h_step_hyp_15352 : IsAbelianHeightsEqPred536) (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310)
    (h_step_hyp_45806 : IsAbsSumLePred) : IsAbelianHeightsLePred104 abelianHeightsDef_696 :=
  h_step_hyp_15352 _ _ (h_step_hyp_18612 _ h_step_hyp_62488 hDiv) h_step_hyp_16146 h_step_hyp_45806 hDiv

theorem core_arithmetic_prop_lem_2884 (hLP : IsAbelianHeightsEqPred170) (h_step_hyp_52294 : IsAbelianHeightsLePred28)
    (h_step_hyp_30600 : IsAbelianHeightsLePred22) (h_step_hyp_16184 : IsAbelianHeightsEqPred196) (hSt : IsAbelianHeightsEqPred806)
    (h_step_hyp_62242 : IsAbelianHeightsEqPred560) (h_step_hyp_57512 : ConvexMeasureNs286) (h_step_hyp_15638 : CombinatoricsGraphNs950) (h_le_hyp_1434 : CoreArithmeticNs2992)
    (h_mem_hyp_3946 : MatrixLinearNs178) (h_eq_hyp_8428 : IsAbsExistsPred314) (h_card_hyp_106 : MatrixLinearNs1624)
    (h_step_hyp_29782 : AbelianHeightsNs472) (h_step_hyp_44392 : IsHasSumEventuallyPred2) (hE : ComplexAnalyticNs44) (h_step_hyp_59138 : IsAbelianHeightsExistsPred192) :
    IsAbelianHeightsExistsPred198 abelianHeightsDef_590 :=
  h_step_hyp_62242 _ (hSt _ (h_step_hyp_16184 _ (h_step_hyp_30600 abelianHeightsDef_50 (by unfold abelianHeightsDef_50; norm_num) h_step_hyp_57512 h_step_hyp_15638 hLP h_le_hyp_1434 h_mem_hyp_3946
    h_step_hyp_52294)) h_eq_hyp_8428 h_card_hyp_106 h_step_hyp_29782 h_step_hyp_44392 hE) h_step_hyp_59138 hE

theorem core_arithmetic_prop_lem_2434 (h_mem_hyp_3828 : IsAbelianHeightsEqPred1000) (h_step_hyp_42308 : IsAbelianHeightsExistsPred198 abelianHeightsDef_590)
    (h_step_hyp_15352 : IsAbelianHeightsLePred104 abelianHeightsDef_696) (h_mem_hyp_4378 : AbelianHeightsNs170)
    (hCoeff : LinearRecurrenceNs114) (h_step_hyp_31798 : IsAbelianHeightsExistsPred232) (h_step_hyp_32798 : IsAbelianHeightsLePred80) :
    IsAbelianHeightsExistsPred224 abelianHeightsDef_356 :=
  h_mem_hyp_3828 _ _ h_mem_hyp_4378 hCoeff h_step_hyp_42308 h_step_hyp_31798 h_step_hyp_15352 h_step_hyp_32798

theorem core_arithmetic_prop_lem_484 (h_step_hyp_5748 : IsCoreArithmeticEqPred876)
    (h_step_hyp_42308 : IsAbelianHeightsExistsPred198 abelianHeightsDef_590) (h_step_hyp_15352 : IsAbelianHeightsLePred104 abelianHeightsDef_696)
    (h_step_hyp_45532 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) →
      IsAbsNeZeroPred68 (abelianHeightsDef_658 K))
    (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114) (h_step_hyp_6154 : IsAbelianHeightsNeZeroPred66)
    (h_step_hyp_31798 : IsAbelianHeightsExistsPred232) (h_step_hyp_32798 : IsAbelianHeightsLePred80) : IsCoreArithmeticEqPred180 := fun K hK =>
  h_step_hyp_5748 _ _ _ h_mem_hyp_4378 hCoeff h_step_hyp_6154 h_step_hyp_42308 h_step_hyp_31798 h_step_hyp_15352 h_step_hyp_32798 (h_step_hyp_45532 K hK)

theorem core_arithmetic_prop_lem_1826 (h_step_hyp_45180 : IsAbelianHeightsEqPred158) (h_step_hyp_20848 : IsAbelianHeightsEqPred838)
    (h_step_hyp_48814 : IsAbelianHeightsEqPred386) (coreArithmeticDef_2040 : IsAbelianHeightsEqPred238) (h_step_hyp_46760 : IsAbelianHeightsEqPred834)
    (hCB : IsAbelianHeightsEqPred786) (hDiv : IsAbelianHeightsEqPred980) (h_step_hyp_15352 : IsAbelianHeightsLePred104 abelianHeightsDef_696)
    (h_step_hyp_36444 : IsMatrixLinearExistsPred452) (h_step_hyp_62488 : IsHasSumNormSumEqZeroPred) (h_step_hyp_16146 : CombinatoricsGraphNs310) (h_step_hyp_53350 : IsMeasurableDvdPred) :
    IsNormLePred30 abelianHeightsDef_764 :=
  hCB _ _ _ (h_step_hyp_48814 _ _ h_step_hyp_36444 (h_step_hyp_20848 _ h_step_hyp_62488 h_step_hyp_16146 h_step_hyp_53350 h_step_hyp_15352) h_step_hyp_45180) coreArithmeticDef_2040
    (h_step_hyp_46760 _ h_step_hyp_36444 hDiv h_step_hyp_45180)

theorem core_arithmetic_prop_lem_1602 (hCS : IsAbelianHeightsEqPred930) (hCB : IsNormLePred30 abelianHeightsDef_764)
    (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114) (h_step_hyp_5940 : IsAbsNeZeroPred42)
    (h_step_hyp_47336 : IsNormNeZeroPred2) : IsNormExistsPred4 abelianHeightsDef_722 :=
  hCS _ h_mem_hyp_4378 hCoeff hCB h_step_hyp_5940 h_step_hyp_47336

theorem core_arithmetic_prop_lem_2430 (hSM : IsMatrixLinearEqPred630) (h_step_hyp_21180 : IsMatrixLinearEqPred286)
    (h_step_hyp_146 : IsMatrixLinearEqPred976) (hNB : IsMatrixLinearEqPred926) (h_step_hyp_18880 : IsMatrixLinearEqPred1300)
    (h_step_hyp_12804 : IsAbelianHeightsEqPred844) (hCB : IsNormLePred30 abelianHeightsDef_764)
    (h_step_hyp_42308 : IsAbelianHeightsExistsPred198 abelianHeightsDef_590)
    (h_step_hyp_9386 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsNormNeZeroPred20 (abelianHeightsDef_248 K))
    (h_step_hyp_40504 : ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 K))
    (h_step_hyp_54988 : ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsCardNeZeroPred2 (abelianHeightsDef_252 K))
    (hInt : IsAbelianHeightsEqPred164) (h_eq_hyp_1224 : IsAbelianHeightsLePred30) (h_step_hyp_21286 : IsAbelianHeightsNeZeroPred84)
    (h_step_hyp_32742 : IsTendstoNeZeroPred) (h_step_hyp_23014 : IsWittSubspaceNeZeroPred16) (h_step_hyp_53980 : IsMatrixDetSumExistsPred2)
    (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114) (h_step_hyp_25126 : IsPrimeLePred22)
    (h_step_hyp_6154 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_40454 : IsPrimeExistsPred28) (h_step_hyp_5940 : IsAbsNeZeroPred42) :
    IsMatrixLinearEqPred1608 := by
  intro K hK
  have hS := core_arithmetic_le_lem_1620 hInt h_eq_hyp_1224 hK
  have h_step_hyp_47336 := hSM h_step_hyp_21286 h_step_hyp_32742
  have hL : IsAbelianHeightsNeZeroPred56 (1 / (abelianHeightsDef_488 (K 49) : ℝ)) := h_step_hyp_40504 _ hS
  have h_step_hyp_4060 : IsLinIndepNeZeroPred2 (matrixLinearDef_356 K) := h_step_hyp_21180 _ _ h_step_hyp_47336 h_step_hyp_23014 hL h_step_hyp_53980
  have hA : IsLinIndepNormLePred (matrixLinearDef_208 K) :=
    h_step_hyp_146 _ _ _ _ _ h_mem_hyp_4378 hCoeff h_step_hyp_6154 hCB (h_step_hyp_9386 K hK) h_step_hyp_47336 (h_step_hyp_54988 _ hS) h_step_hyp_4060
  exact ⟨hA, hNB _ _ _ _ h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_6154 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 hCB (h_step_hyp_9386 K hK),
    h_step_hyp_18880 _ _ _ hA h_step_hyp_5940 h_step_hyp_47336 h_step_hyp_23014 hL h_step_hyp_53980, h_step_hyp_4060⟩

theorem core_arithmetic_prop_lem_1304 (hSM : IsMatrixLinearEqPred630) (h_step_hyp_21180 : IsMatrixLinearEqPred286)
    (hSB : IsMatrixLinearEqPred1854) (h_step_hyp_61504 : IsMatrixLinearEqPred1342)
    (h_step_hyp_12804 : IsAbelianHeightsEqPred844) (hCB : IsNormLePred30 abelianHeightsDef_764)
    (h_step_hyp_42308 : IsAbelianHeightsExistsPred198 abelianHeightsDef_590)
    (h_step_hyp_9386 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → IsNormNeZeroPred20 (abelianHeightsDef_248 K))
    (h_step_hyp_40504 : ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsAbelianHeightsNeZeroPred56 (coreArithmeticDef_2072 K))
    (h_step_hyp_54988 : ∀ K : ℕ, IsAbsNePred4 (1 / 50) K → IsCardNeZeroPred2 (abelianHeightsDef_252 K))
    (hInt : IsAbelianHeightsEqPred164) (h_eq_hyp_1224 : IsAbelianHeightsLePred30) (h_step_hyp_21286 : IsAbelianHeightsNeZeroPred84)
    (h_step_hyp_32742 : IsTendstoNeZeroPred) (h_step_hyp_23014 : IsWittSubspaceNeZeroPred16) (h_step_hyp_53980 : IsMatrixDetSumExistsPred2)
    (h_mem_hyp_4378 : AbelianHeightsNs170) (hCoeff : LinearRecurrenceNs114) (h_step_hyp_25126 : IsPrimeLePred22)
    (h_step_hyp_6154 : IsAbelianHeightsNeZeroPred66) (h_step_hyp_40454 : IsPrimeExistsPred28) : IsMatrixLinearEqPred496 := by
  intro K hK
  have hS := core_arithmetic_le_lem_1620 hInt h_eq_hyp_1224 hK
  have h_step_hyp_47336 := hSM h_step_hyp_21286 h_step_hyp_32742
  have hL : IsAbelianHeightsNeZeroPred56 (1 / (abelianHeightsDef_488 (K 49) : ℝ)) := h_step_hyp_40504 _ hS
  have h_step_hyp_4060 : IsLinIndepNeZeroPred2 (matrixLinearDef_356 K) := h_step_hyp_21180 _ _ h_step_hyp_47336 h_step_hyp_23014 hL h_step_hyp_53980
  exact ⟨hSB _ _ _ _ _ _ _ h_mem_hyp_4378 hCoeff h_step_hyp_25126 h_step_hyp_6154 h_step_hyp_42308 h_step_hyp_40454 h_step_hyp_12804 hCB (h_step_hyp_9386 K hK) h_step_hyp_47336
    (h_step_hyp_54988 _ hS) h_step_hyp_4060, h_step_hyp_61504 _ _ h_step_hyp_47336 h_step_hyp_23014 hL h_step_hyp_53980⟩

theorem core_arithmetic_prop_lem_2606 (hCA : IsMatrixLinearEqPred1278)
    (h_step_hyp_37654 : IsCoreArithmeticEqPred180) (h_step_hyp_54644 : IsMatrixLinearEqPred1608) (h_step_hyp_20638 : IsAbelianHeightsExistsPred252)
    (h_mem_hyp_4378 : AbelianHeightsNs170) (h_step_hyp_45090 : IsWittSubspaceNeZeroPred50) (h_step_hyp_6154 : IsAbelianHeightsNeZeroPred66)
    (h_eq_hyp_8428 : IsWittSubspaceNeZeroPred36) : IsMatrixLinearEqPred1444 := fun K hK hMod =>
  hCA _ _ h_step_hyp_20638 h_mem_hyp_4378 h_step_hyp_45090 h_step_hyp_6154 h_eq_hyp_8428 (h_step_hyp_37654 K hK) (h_step_hyp_54644 K hK).1 hMod

end Corollaries
