module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero
public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureNe

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

theorem core_arithmetic_exists_lem_960 (h : IsAbelianHeightsExistsPred226) : ∃ K : ℕ → ℕ, IsFinPlaceLogHeightDiscrNeZeroPred K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem core_arithmetic_le_lem_1386 (h : IsMvpolyPolyPrimeExistsPred8) : ∃ C : ℕ → ℕ, IsCoprimeCardLePred C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem core_arithmetic_prop_lem_1394 (h₁ : IsCoprimeNeZeroPred6) (h₂ : IsCoreArithmeticEqPred718)
    (h₃ : IsCoreArithmeticEqPred1660) (h₄ : IsCoreArithmeticEqPred1596) (h₅ : IsCoreArithmeticEqPred966) (h₆ : IsCardLePred104)
    (h₇ : IsCoreArithmeticEqPred1984) (h₈ : IsCoreArithmeticEqPred1826) : IsCoreArithmeticEqPred480 :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem core_arithmetic_prop_lem_3212 (h : IsCoreArithmeticEqPred480) (h₆ : IsCardLePred104)
    (h₉ : IsCoreArithmeticEqPred1272) (h₁₀ : CoreArithmeticNs3458) (h₁₁ : IsCoreArithmeticEqPred2116) : IsCoreArithmeticEqPred1240 :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem core_arithmetic_prop_lem_418 (h : IsCoreArithmeticEqPred480) (h' : IsCoreArithmeticEqPred1240)
    (h₁₂ : IsCoreArithmeticNeZeroPred18) (h₁₃ : IsCoreArithmeticEqPred1312) : IsCoreArithmeticEqPred2594 :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem core_arithmetic_prop_lem_3794 (h : IsCoreArithmeticEqPred480) (h₁ : IsConvexMeasureNePred4)
    (h₂ : IsAbsLePred158) (h₃ : IsNcardAbsLePred2) (h₄ : IsAbsSumLePred28) (h₅ : IsConvexMeasureEqPred52)
    (h₆ : IsConvexMeasureEqPred110) (h₇ : IsNcardAbsSumLePred4) (h₈ : IsAbsSumLePred14)
    (h₉ : IsConvexMeasureEqPred76) (h₁₀ : IsConvexMeasureEqPred238) (h₁₁ : IsConvexMeasureEqPred42) :
    IsCoreArithmeticEqPred2094 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem core_arithmetic_eq_lem_19846 (h : IsCoreArithmeticEqPred480) : IsCoreArithmeticEqPred2708 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := core_arithmetic_exists_lem_960 hA
  obtain ⟨C, hC⟩ := core_arithmetic_le_lem_1386 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨convexMeasureDef_732 K C n, fun X Z hX IsConvexMeasureExistsPred82 S hS => (h K C hK hC n X Z hX IsConvexMeasureExistsPred82 S hS).trans ?_⟩
  gcongr

theorem core_arithmetic_eq_lem_8068 (h : IsCoreArithmeticEqPred1240) : IsCoreArithmeticEqPred1574 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := core_arithmetic_exists_lem_960 hA
  obtain ⟨C, hC⟩ := core_arithmetic_le_lem_1386 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨coreArithmeticDef_2294 (convexMeasureDef_732 K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem core_arithmetic_eq_lem_16396 (h : IsCoreArithmeticEqPred2594) : IsCoreArithmeticEqPred2924 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := core_arithmetic_exists_lem_960 hA
  obtain ⟨C, hC⟩ := core_arithmetic_le_lem_1386 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨convexMeasureDef_780 (convexMeasureDef_732 K C) (coreArithmeticDef_2294 (convexMeasureDef_732 K C)) n,
    fun X Z hX IsConvexMeasureExistsPred82 S hS => (h K C hK hC n X Z hX IsConvexMeasureExistsPred82 S hS).trans ?_⟩
  gcongr

theorem core_arithmetic_eq_lem_4890 (h : IsCoreArithmeticEqPred2094) : IsCoreArithmeticEqPred1050 := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := core_arithmetic_exists_lem_960 hA
  obtain ⟨C, hC⟩ := core_arithmetic_le_lem_1386 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨convexMeasureDef_664 (convexMeasureDef_732 K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end Corollaries.ConvexMeasureNs782
