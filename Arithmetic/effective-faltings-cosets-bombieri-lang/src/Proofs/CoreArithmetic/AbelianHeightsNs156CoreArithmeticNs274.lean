module
public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Arithmetic2.V.EffectiveForm

def CoreArithmeticNs274 (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (core_arithmetic_le_lem_1038 G j)

variable {G : ℕ → ℕ}

theorem core_arithmetic_prop_lem_772 (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i < j) :
    Lift (core_arithmetic_le_lem_1038 G i) (core_arithmetic_le_lem_1038 G j) :=
  hG.core_arithmetic_le_lem_572 i (hG.discr_log_abs_le_lem_54 hij)

theorem tensor_liouville_le_lem_134 (hG : CoreArithmeticNs3170 G) (j b : ℕ) : G b ≤ core_arithmetic_le_lem_1038 G j b :=
  hG.discr_log_abs_le_lem_54 (Nat.zero_le j) b

theorem CoreArithmeticNs274.matrix_linear_eq_lem_192 (hG : CoreArithmeticNs3170 G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (core_arithmetic_le_lem_1038 G k) G' → P G') : CoreArithmeticNs274 G (k + 1) P :=
  fun _ hj => h _ (core_arithmetic_prop_lem_772 hG hj)

theorem core_arithmetic_prop_lem_668 (h₁ : IsLinearRecurrenceEqPred124) (h₂ : IsLinearRecurrenceEqPred26) (h₃ : IsLinearRecurrenceEqPred80)
    (h₄ : IsLinearRecurrenceEqPred18) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : IsSeparableCoeffNatDegLePred8 C) :
    CoreArithmeticNs274 (IsAbsExistsPred38 C) 4 IsDiscrNatDegNeZeroPred := by
  have hG := abelian_heights_subset_lem_12 C
  have a₀ := abelian_heights_prop_lem_282 hC (tensor_liouville_le_lem_134 hG 0)
  have a₁ := h₁ _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 2 < 3)) a₂
  exact CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 3 fun _ h => h₄ _ _ h a₃

theorem core_arithmetic_prop_lem_1594 (h₁ : IsLinearRecurrenceEqPred124) (h₂ : IsLinearRecurrenceEqPred26) (h₃ : IsLinearRecurrenceEqPred80)
    (h₄ : IsLinearRecurrenceEqPred18) (h₅ : IsLinearRecurrenceEqPred66) (h₆ : IsLinearRecurrenceEqPred180)
    (h₇ : IsLinearRecurrenceEqPred156) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : IsSeparableCoeffNatDegLePred8 C) :
    (CoreArithmeticFieldNs32 (linearRecurrenceDef_162 C) ∧ CoreArithmeticFieldNs10 (linearRecurrenceDef_162 C 2)) ∧
      CoreArithmeticFieldNs16 (linearRecurrenceDef_162 C) ∧
        CoreArithmeticFieldNs40 (linearRecurrenceDef_162 C) ∧ CoreArithmeticFieldNs2 (linearRecurrenceDef_162 C 3) :=
  have h := core_arithmetic_prop_lem_668 h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (core_arithmetic_prop_lem_772 (abelian_heights_subset_lem_12 C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def IsCoreArithmeticEqPred2780 (G : ℕ → ℕ) : Prop :=
  IsNatDegExistsPred20 G ∧ IsCoprimeExistsPred34 G ∧ IsAbelianHeightsNeZeroPred96 G ∧ CombinatoricsGraphNs954 G ∧ IsFinrankExistsPred170 G ∧
    IsFinrankSeparableExistsPred G ∧ MatrixLinearStruct260 G ∧ IsMvpolyPolyEqPred24 G

theorem core_arithmetic_prop_lem_1698 (h_step_hyp_55686 : CoeffNatDegAbsStruct) (h_step_hyp_26010 : MatrixCardStruct14)
    (h_step_hyp_23212 : CardCoeffStruct4)
    (h_step_hyp_18920 : IsAbelianHeightsEqPred316) (h_step_hyp_37536 : IsAbelianHeightsEqPred1132)
    (h_step_hyp_51968 : IsAbelianHeightsEqPred416)
    (h_step_hyp_10270 : IsAbelianHeightsEqPred460) (h_step_hyp_39950 : LinearRecurrenceNs50)
    (h_step_hyp_11778 : AbelianHeightsNs224)
    (h_step_hyp_39082 : IsAbelianHeightsEqPred278) (hG : CoreArithmeticNs3170 G) : CoreArithmeticNs274 G 2 IsCoreArithmeticEqPred2780 := by
  have l := core_arithmetic_prop_lem_772 hG (by norm_num : 0 < 1)
  refine CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 1 fun G' h => ?_
  have hc := h_step_hyp_37536 _ _ h (h_step_hyp_18920 _ _ l h_step_hyp_26010)
  exact ⟨h_step_hyp_18920 _ _ h h_step_hyp_26010, hc.1, hc.2, h_step_hyp_51968 _ _ h h_step_hyp_55686
    h_step_hyp_23212, h_step_hyp_10270 _ _ h, h_step_hyp_39950 _ _ h h_step_hyp_55686
      (h_step_hyp_10270 _ _ l),
    h_step_hyp_11778 _ _ h (h_step_hyp_10270 _ _ l), h_step_hyp_39082 _ _ h⟩

theorem core_arithmetic_eq_of_finrank_lem_2 (h_step_hyp_53032 : CoeffNatDegStruct2) (h_step_hyp_55686 : CoeffNatDegAbsStruct)
    (h_step_hyp_38866 : IsFinrankLePred44)
    (hG : CoreArithmeticNs3170 G) (hT : CoreArithmeticNs274 G 2 IsCoreArithmeticEqPred2780) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : IsSeparableLePred8 F (core_arithmetic_le_lem_1038 G 2) g) :
    CoreArithmeticNs274 G 3 fun G' => IsSeparableNatDegNeZeroPred F G' g :=
  have h := hT 2 le_rfl
  CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 2 fun _ l => h_step_hyp_38866 _ _ l h_step_hyp_53032 h_step_hyp_55686 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def IsCoreArithmeticEqPred664 (G : ℕ → ℕ) : Prop := IsFinrankSumNeZeroPred2 G ∧ IsPolyPrimeSpectrumValExistsPred G ∧ IsPolyPrimeSpectrumCoprimeExistsPred G

theorem core_arithmetic_prop_lem_1140 (h_step_hyp_11438 : PrimeSpectrumCardValStruct) (h_step_hyp_42420 : MvpolyPolyFinrankStruct50)
    (h_step_hyp_39082 : IsAbelianHeightsEqPred278)
    (h_step_hyp_36650 : IsMvpolyPolyEqPred74) (h_step_hyp_53722 : IsAbelianHeightsEqPred188) (h_step_hyp_20400 : IsAbelianHeightsEqPred228)
    (h_step_hyp_62612 : IsAbelianHeightsEqPred442)
    (h_step_hyp_19196 : AbelianHeightsStruct14) (h_step_hyp_42510 : IsAbelianHeightsEqPred288) (h_step_hyp_2972 : IsAbelianHeightsEqPred220)
    (h_step_hyp_9312 : IsAbelianHeightsEqPred668)
    (hG : CoreArithmeticNs3170 G) (hT : CoreArithmeticNs274 (jump (jump G)) 2 IsCoreArithmeticEqPred2780) :
    CoreArithmeticNs274 (jump (jump G)) 5 IsCoreArithmeticEqPred664 := by
  have matrix_eq_zero_lem_168 := hG.jump.jump
  have hc : IsMvpolyPolyEqPred24 (jump G) := h_step_hyp_39082 G _ (CoreArithmeticNs78.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := h_step_hyp_42510 (jump G) _ ⟨hG.jump, tensor_liouville_le_lem_134 matrix_eq_zero_lem_168 4⟩ h_step_hyp_36650 hc
  have a₃ := h_step_hyp_53722 _ _ (core_arithmetic_prop_lem_772 matrix_eq_zero_lem_168 (by norm_num : 2 < 3)) h_step_hyp_36650
    (hT 2 le_rfl).1
  have a₄ := h_step_hyp_20400 _ _ (core_arithmetic_prop_lem_772 matrix_eq_zero_lem_168 (by norm_num : 3 < 4)) h_step_hyp_42420 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact CoreArithmeticNs274.matrix_linear_eq_lem_192 matrix_eq_zero_lem_168 4 fun _ l =>
    ⟨h_step_hyp_62612 _ _ l a₄ hp, h_step_hyp_2972 _ _ l h_step_hyp_11438 h_step_hyp_19196 hi hd hb hq,
      h_step_hyp_9312 _ _ l h_step_hyp_11438 h_step_hyp_19196 hi hd hb hq⟩

theorem core_arithmetic_prop_of_finrank_lem_8 (h_step_hyp_53032 : CoeffNatDegStruct2) (h_step_hyp_55686 : CoeffNatDegAbsStruct)
    (h_step_hyp_38866 : IsFinrankLePred44)
    (h_step_hyp_13194 : PrimeSpectrumSumStruct2) (h_step_hyp_17584 : PolyNatDegStruct10)
    (h_step_hyp_32610 : CardStruct78)
    (h_step_hyp_53738 : PolyCoprimeCardStruct) (h_step_hyp_21292 : IsAbelianHeightsEqPred162)
    (h_step_hyp_20568 : IsFinrankLePred50)
    (h_step_hyp_29556 : IsFinrankLePred32) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : CoreArithmeticNs274 (jump (jump (IsAbsExistsPred38 A))) 2 IsCoreArithmeticEqPred2780)
    (hO : CoreArithmeticNs274 (jump (jump (IsAbsExistsPred38 A))) 5 IsCoreArithmeticEqPred664)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : IsSeparableLePred8 F (core_arithmetic_le_lem_1038 (jump (jump (IsAbsExistsPred38 A))) 2) g) :
    CoreArithmeticFieldNs46 F g (abelianHeightsDef_544 A g) ∧ CoreArithmeticFieldNs22 F g (abelianHeightsDef_544 A g) := by
  have matrix_eq_zero_lem_168 := (abelian_heights_subset_lem_12 A).jump.jump
  have hr := h_step_hyp_21292 _ _ (core_arithmetic_prop_lem_772 matrix_eq_zero_lem_168 (by norm_num : 3 < 5)) h_step_hyp_53032 F g
    (core_arithmetic_eq_of_finrank_lem_2 h_step_hyp_53032 h_step_hyp_55686 h_step_hyp_38866 matrix_eq_zero_lem_168 hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := core_arithmetic_prop_lem_772 matrix_eq_zero_lem_168 (by norm_num : 5 < 9)
  exact ⟨h_step_hyp_20568 _ _ l h_step_hyp_55686 h_step_hyp_13194 h_step_hyp_17584 he hl g F hF hr,
    h_step_hyp_29556 _ _ l h_step_hyp_55686 h_step_hyp_13194 h_step_hyp_32610 h_step_hyp_53738 he
      hl ho g F hF hr⟩

theorem core_arithmetic_le_lem_5000 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    IsAbsExistsPred38 A b ≤ core_arithmetic_le_lem_1038 (jump (jump (IsAbsExistsPred38 A))) j b :=
  have hG := abelian_heights_subset_lem_12 A
  ((hG.core_arithmetic_le_lem_3312 b).trans (hG.jump.core_arithmetic_le_lem_3312 b)).trans (tensor_liouville_le_lem_134 hG.jump.jump j b)

theorem core_arithmetic_eq_lem_13118 (h_step_hyp_57748 : AbelianHeightsStruct112) (h_step_hyp_55686 : CoeffNatDegAbsStruct)
    (h_step_hyp_54286 : IsCoreArithmeticEqPred2276)
    (h_step_hyp_60936 : IsAbelianHeightsEqPred650) (h_step_hyp_49960 : IsAbelianHeightsEqPred226)
    (h_step_hyp_38470 : IsAbelianHeightsEqPred184)
    (h_step_hyp_9780 : IsAbelianHeightsEqPred242) (hG : CoreArithmeticNs3170 G) (hR : IsCoprimeSeparableNatDegNeZeroPred2 (core_arithmetic_le_lem_1038 G 0)) :
    CoreArithmeticNs274 G 4 fun G' => IsAbelianHeightsNeZeroPred6 G' ∧ IsAbelianHeightsLtPred2 G' := by
  have a₁ := h_step_hyp_54286 _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 0 < 1)) h_step_hyp_55686
    h_step_hyp_57748 hR
  have a₂ := h_step_hyp_60936 _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 1 < 2)) a₁
  have l := core_arithmetic_prop_lem_772 hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨h_step_hyp_38470 _ _ (core_arithmetic_prop_lem_772 hG (by omega)) a₂,
    h_step_hyp_9780 _ _ (core_arithmetic_prop_lem_772 hG hj) (h_step_hyp_49960 _ _ l)
      (h_step_hyp_38470 _ _ l a₂)⟩

theorem core_arithmetic_prop_lem_1212 (h_step_hyp_53032 : CoeffNatDegStruct2)
    (h_step_hyp_57748 : AbelianHeightsStruct112)
    (h_step_hyp_55686 : CoeffNatDegAbsStruct) (h_step_hyp_11438 : PrimeSpectrumCardValStruct) (h_step_hyp_26010 : MatrixCardStruct14)
    (h_step_hyp_23212 : CardCoeffStruct4)
    (h_step_hyp_42420 : MvpolyPolyFinrankStruct50) (h_step_hyp_38866 : IsFinrankLePred44) (h_step_hyp_25868 : IsAbelianHeightsEqPred100)
    (h_step_hyp_37102 : IsLogHeightLogAbsNeZeroPred)
    (h_step_hyp_40948 : IsAbelianHeightsEqPred366) (h_step_hyp_58546 : IsAbelianHeightsEqPred1184)
    (h_step_hyp_13674 : IsAbelianHeightsEqPred558)
    (h_step_hyp_58634 : IsAbelianHeightsEqPred544) (h_step_hyp_62722 : IsAbelianHeightsEqPred552)
    (h_step_hyp_52464 : IsAbelianHeightsEqPred892)
    (h_step_hyp_63150 : IsAbelianHeightsEqPred110) (h_step_hyp_23856 : IsAbelianHeightsEqPred702)
    (h_step_hyp_50486 : IsAbelianHeightsExistsPred42)
    (h_step_hyp_51766 : IsAbelianHeightsEqPred808) (h_step_hyp_40322 : IsAbelianHeightsEqPred748)
    (hG : CoreArithmeticNs3170 G)
    (hT : CoreArithmeticNs274 G 2 IsCoreArithmeticEqPred2780)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AbelianHeightsFieldNs2 g F →
      IsSeparableLePred8 F (core_arithmetic_le_lem_1038 G 2) g) : CoreArithmeticNs274 G 8 IsAbelianHeightsEqPred324 := by
  have l₃ := core_arithmetic_prop_lem_772 hG (by norm_num : 3 < 4)
  have l₄ := core_arithmetic_prop_lem_772 hG (by norm_num : 4 < 5)
  have l₅ := core_arithmetic_prop_lem_772 hG (by norm_num : 5 < 6)
  have a₄ : IsAbelianHeightsEqPred44 (core_arithmetic_le_lem_1038 G 4) := fun g F _ _ hF =>
    h_step_hyp_25868 _ _ l₃ h_step_hyp_23212 F g
      (core_arithmetic_eq_of_finrank_lem_2 h_step_hyp_53032 h_step_hyp_55686 h_step_hyp_38866 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := h_step_hyp_13674 _ _ l₄ a₄ (h_step_hyp_40948 _ _ l₃ h_step_hyp_11438)
    (h_step_hyp_58546 _ _ l₃ h_step_hyp_37102 h_step_hyp_42420)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := h_step_hyp_52464 _ _ l₅ h_step_hyp_55686 (h_step_hyp_58634 _ _ l₄ h_step_hyp_26010) a₅
    (h_step_hyp_62722 _ _ l₄ h_step_hyp_42420 (hT 4 (by norm_num)).1) hd hq
  have a₇ := h_step_hyp_51766 _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 6 < 7))
    (h_step_hyp_23856 h_step_hyp_57748) h_step_hyp_50486
      (h_step_hyp_63150 _ _ l₅ h_step_hyp_57748) a₆
  exact CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 7 fun _ l => h_step_hyp_40322 _ _ l a₇

theorem core_arithmetic_prop_lem_3716 (h_step_hyp_49960 : IsAbelianHeightsEqPred226)
    (h_step_hyp_3760 : IsAbelianHeightsEqPred506)
    (h_step_hyp_56830 : IsAbelianHeightsEqPred656) (h_step_hyp_62080 : IsAbelianHeightsEqPred1004)
    (h_step_hyp_58774 : IsAbelianHeightsEqPred200)
    (h_step_hyp_26564 : IsAbelianHeightsEqPred1178) (hG : CoreArithmeticNs3170 G)
    (hF : CoreArithmeticNs274 G 4 fun G' => IsAbelianHeightsNeZeroPred6 G' ∧ IsAbelianHeightsLtPred2 G')
    (hC : CoreArithmeticNs274 G 8 IsAbelianHeightsEqPred324) :
    CoreArithmeticFieldNs38 (core_arithmetic_le_lem_1038 G 12) ∧ CoreArithmeticFieldNs18 (core_arithmetic_le_lem_1038 G 12) ∧
      CoreArithmeticFieldNs28 (core_arithmetic_le_lem_1038 G 12) ∧ CoreArithmeticFieldNs26 (core_arithmetic_le_lem_1038 G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : CoreArithmeticNs274 G 9 CoreArithmeticFieldNs38 := CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 8 fun _ l =>
    (h_step_hyp_56830 _).2
    (h_step_hyp_3760 _ _ l (h_step_hyp_49960 _ _ (core_arithmetic_prop_lem_772 hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : CoreArithmeticNs274 G 10 CoreArithmeticFieldNs18 :=
    CoreArithmeticNs274.matrix_linear_eq_lem_192 hG 9 fun _ l => h_step_hyp_62080 _ _ l (a₉ 9 le_rfl)
  have l := core_arithmetic_prop_lem_772 hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), h_step_hyp_58774 _ _ l (a₁₀ 10 le_rfl),
    h_step_hyp_26564 _ _ l (a₁₀ 10 le_rfl)⟩

end Corollaries.AbelianHeightsNs156
