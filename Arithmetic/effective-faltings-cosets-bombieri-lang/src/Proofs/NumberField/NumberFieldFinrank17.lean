module
public import Proofs.NumberField.NumberFieldPolyFinrank25
public import Proofs.NumberField.NumberFieldMvpolyPoly91
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open NumberField Module aux_sym_5167.V.aux_sym_7037

def AuxNs519 (G : ℕ → ℕ) (k : ℕ) (P : (ℕ → ℕ) → Prop) : Prop :=
  ∀ j, k ≤ j → P (aux_sym_1745 G j)

variable {G : ℕ → ℕ}

theorem aux_lem_6491 (hG : aux_sym_8606 G) {i j : ℕ} (hij : i < j) :
    Lift (aux_sym_1745 G i) (aux_sym_1745 G j) :=
  hG.aux_sym_1034 i (hG.aux_sym_10940 hij)

theorem aux_le_lem_4703 (hG : aux_sym_8606 G) (j b : ℕ) : G b ≤ aux_sym_1745 G j b :=
  hG.aux_sym_10940 (Nat.zero_le j) b

theorem AuxNs519.aux_sym_302 (hG : aux_sym_8606 G) (k : ℕ) {P : (ℕ → ℕ) → Prop}
    (h : ∀ G', Lift (aux_sym_1745 G k) G' → P G') : AuxNs519 G (k + 1) P :=
  fun _ hj => h _ (aux_lem_6491 hG hj)

theorem aux_lem_5571 (h₁ : auxDef_7368) (h₂ : auxDef_1442) (h₃ : auxDef_5097)
    (h₄ : auxDef_1183) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : polyCoeffDef_19 C) :
    AuxNs519 (auxDef_780 C) 4 polyEvalDef_13 := by
  have hG := aux_lem_23927 C
  have a₀ := aux_lem_12468 hC (aux_le_lem_4703 hG 0)
  have a₁ := h₁ _ _ (aux_lem_6491 hG (by norm_num : 0 < 1)) a₀
  have a₂ := h₂ _ _ (aux_lem_6491 hG (by norm_num : 1 < 2)) a₁
  have a₃ := h₃ _ _ (aux_lem_6491 hG (by norm_num : 2 < 3)) a₂
  exact AuxNs519.aux_sym_302 hG 3 fun _ h => h₄ _ _ h a₃

theorem aux_lem_13555 (h₁ : auxDef_7368) (h₂ : auxDef_1442) (h₃ : auxDef_5097)
    (h₄ : auxDef_1183) (h₅ : auxDef_4395) (h₆ : auxDef_10769)
    (h₇ : auxDef_9100) {C : ℕ → ℕ → ℕ → ℕ → ℕ} (hC : polyCoeffDef_19 C) :
    (AuxNs5176 (auxDef_10037 C) ∧ AuxNs2490 (auxDef_10037 C 2)) ∧
      AuxNs2961 (auxDef_10037 C) ∧
        AuxNs5601 (auxDef_10037 C) ∧ AuxNs1234 (auxDef_10037 C 3) :=
  have h := aux_lem_5571 h₁ h₂ h₃ h₄ hC
  ⟨h₅ _ (h 5 (by norm_num)), h₆ _ (h 5 (by norm_num)),
    h₇ _ _ (aux_lem_6491 (aux_lem_23927 C) (by norm_num : 4 < 5)) (h 4 le_rfl)⟩

def auxDef_12856 (G : ℕ → ℕ) : Prop :=
  numberFieldPolyDef_17 G ∧ numberFieldPolyDef_18 G ∧ numberFieldPolyDef_24 G ∧ AuxNs6130 G ∧ numberFieldPolyFinrankDef_58 G ∧
    auxDef_518 G ∧ auxDef_9984 G ∧ numberFieldMvpolyDef_3 G

theorem aux_lem_14406 (h_step_49310 : numberFieldPolyCoeffDef_3) (h_step_22998 : numberFieldMatrixCardDef)
    (h_step_20540 : numberFieldCardCoeffDef)
    (h_step_16713 : auxDef_3818) (h_step_33137 : auxDef_13536)
    (h_step_46021 : auxDef_4940)
    (h_step_9039 : auxDef_5397) (h_step_35258 : AuxNs2097)
    (h_step_10362 : AuxNs2620)
    (h_step_34541 : auxDef_3515) (hG : aux_sym_8606 G) : AuxNs519 G 2 auxDef_12856 := by
  have l := aux_lem_6491 hG (by norm_num : 0 < 1)
  refine AuxNs519.aux_sym_302 hG 1 fun G' h => ?_
  have hc := h_step_33137 _ _ h (h_step_16713 _ _ l h_step_22998)
  exact ⟨h_step_16713 _ _ h h_step_22998, hc.1, hc.2, h_step_46021 _ _ h h_step_49310
    h_step_20540, h_step_9039 _ _ h, h_step_35258 _ _ h h_step_49310
      (h_step_9039 _ _ l),
    h_step_10362 _ _ h (h_step_9039 _ _ l), h_step_34541 _ _ h⟩

theorem of_number_field_finrank_lem_4 (h_step_46943 : numberFieldPolyCoeffDef_2) (h_step_49310 : numberFieldPolyCoeffDef_3)
    (h_step_34336 : numberFieldFinrankDef_79)
    (hG : aux_sym_8606 G) (hT : AuxNs519 G 2 auxDef_12856) {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : finrank ℚ F ≤ g) (hL : numberFieldPolyDef_16 F (aux_sym_1745 G 2) g) :
    AuxNs519 G 3 fun G' => numberFieldPolyEvalDef_3 F G' g :=
  have h := hT 2 le_rfl
  AuxNs519.aux_sym_302 hG 2 fun _ l => h_step_34336 _ _ l h_step_46943 h_step_49310 h.2.2.2.2.2.1
    h.2.2.1 F g hF hL

def auxDef_3156 (G : ℕ → ℕ) : Prop := numberFieldFinrankFinsetDef_31 G ∧ numberFieldPolyFinsetDef_2 G ∧ numberFieldPolyFinsetDef_7 G

theorem aux_lem_9694 (h_step_10038 : numberFieldFinsetCardDef_2) (h_step_37446 : numberFieldMvpolyFinrankDef_120)
    (h_step_34541 : auxDef_3515)
    (h_step_32343 : numberFieldMvpolyDef_8) (h_step_47548 : auxDef_2444) (h_step_18049 : auxDef_2970)
    (h_step_55431 : auxDef_5293)
    (h_step_16977 : auxDef_742) (h_step_37527 : auxDef_3572) (h_step_2576 : auxDef_2820)
    (h_step_8180 : auxDef_7872)
    (hG : aux_sym_8606 G) (hT : AuxNs519 (aux_sym_1727 (aux_sym_1727 G)) 2 auxDef_12856) :
    AuxNs519 (aux_sym_1727 (aux_sym_1727 G)) 5 auxDef_3156 := by
  have aux_sym_5952 := hG.aux_sym_1727.aux_sym_1727
  have hc : numberFieldMvpolyDef_3 (aux_sym_1727 G) := h_step_34541 G _ (AuxNs156.lift (i := 0) ⟨hG, fun _ => le_rfl⟩)
  have hi := h_step_37527 (aux_sym_1727 G) _ ⟨hG.aux_sym_1727, aux_le_lem_4703 aux_sym_5952 4⟩ h_step_32343 hc
  have a₃ := h_step_47548 _ _ (aux_lem_6491 aux_sym_5952 (by norm_num : 2 < 3)) h_step_32343
    (hT 2 le_rfl).1
  have a₄ := h_step_18049 _ _ (aux_lem_6491 aux_sym_5952 (by norm_num : 3 < 4)) h_step_37446 a₃
  obtain ⟨-, hb, hq, hd, -, -, hp, -⟩ := hT 4 (by norm_num)
  exact AuxNs519.aux_sym_302 aux_sym_5952 4 fun _ l =>
    ⟨h_step_55431 _ _ l a₄ hp, h_step_2576 _ _ l h_step_10038 h_step_16977 hi hd hb hq,
      h_step_8180 _ _ l h_step_10038 h_step_16977 hi hd hb hq⟩

theorem of_number_field_finrank_lem_9 (h_step_46943 : numberFieldPolyCoeffDef_2) (h_step_49310 : numberFieldPolyCoeffDef_3)
    (h_step_34336 : numberFieldFinrankDef_79)
    (h_step_11636 : numberFieldFinsetSumDef_5) (h_step_15503 : numberFieldPolyDef_22)
    (h_step_28733 : numberFieldFinsetCardDef_7)
    (h_step_47561 : numberFieldPolyFinsetDef_3) (h_step_18823 : numberFieldDef_36)
    (h_step_18198 : numberFieldFinrankDef_86)
    (h_step_26115 : numberFieldFinrankDef_55) {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hT : AuxNs519 (aux_sym_1727 (aux_sym_1727 (auxDef_780 A))) 2 auxDef_12856)
    (hO : AuxNs519 (aux_sym_1727 (aux_sym_1727 (auxDef_780 A))) 5 auxDef_3156)
    {F : Type} [Field F] [NumberField F] {g : ℕ} (hF : finrank ℚ F ≤ g)
    (hL : numberFieldPolyDef_16 F (aux_sym_1745 (aux_sym_1727 (aux_sym_1727 (auxDef_780 A))) 2) g) :
    AuxNs6455 F g (auxDef_8733 A g) ∧ AuxNs3777 F g (auxDef_8733 A g) := by
  have aux_sym_5952 := (aux_lem_23927 A).aux_sym_1727.aux_sym_1727
  have hr := h_step_18823 _ _ (aux_lem_6491 aux_sym_5952 (by norm_num : 3 < 5)) h_step_46943 F g
    (of_number_field_finrank_lem_4 h_step_46943 h_step_49310 h_step_34336 aux_sym_5952 hT hF hL 3 le_rfl)
  obtain ⟨he, hl, ho⟩ := hO 5 le_rfl
  have l := aux_lem_6491 aux_sym_5952 (by norm_num : 5 < 9)
  exact ⟨h_step_18198 _ _ l h_step_49310 h_step_11636 h_step_15503 he hl g F hF hr,
    h_step_26115 _ _ l h_step_49310 h_step_11636 h_step_28733 h_step_47561 he
      hl ho g F hF hr⟩

theorem aux_le_lem_7743 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (j b : ℕ) :
    auxDef_780 A b ≤ aux_sym_1745 (aux_sym_1727 (aux_sym_1727 (auxDef_780 A))) j b :=
  have hG := aux_lem_23927 A
  ((hG.aux_sym_5424 b).trans (hG.aux_sym_1727.aux_sym_5424 b)).trans (aux_le_lem_4703 hG.aux_sym_1727.aux_sym_1727 j b)

theorem aux_lem_16965 (h_step_51114 : numberFieldDef_94) (h_step_49310 : numberFieldPolyCoeffDef_3)
    (h_step_48073 : auxDef_10729)
    (h_step_53918 : auxDef_7639) (h_step_44205 : auxDef_2934)
    (h_step_33969 : auxDef_2415)
    (h_step_8604 : auxDef_3125) (hG : aux_sym_8606 G) (hR : polyDef_137 (aux_sym_1745 G 0)) :
    AuxNs519 G 4 fun G' => complexDef_49 G' ∧ complexDistDef_3 G' := by
  have a₁ := h_step_48073 _ _ (aux_lem_6491 hG (by norm_num : 0 < 1)) h_step_49310
    h_step_51114 hR
  have a₂ := h_step_53918 _ _ (aux_lem_6491 hG (by norm_num : 1 < 2)) a₁
  have l := aux_lem_6491 hG (by norm_num : 2 < 3)
  intro j hj
  exact ⟨h_step_33969 _ _ (aux_lem_6491 hG (by omega)) a₂,
    h_step_8604 _ _ (aux_lem_6491 hG hj) (h_step_44205 _ _ l)
      (h_step_33969 _ _ l a₂)⟩

theorem of_number_field_lem_31 (h_step_46943 : numberFieldPolyCoeffDef_2)
    (h_step_51114 : numberFieldDef_94)
    (h_step_49310 : numberFieldPolyCoeffDef_3) (h_step_10038 : numberFieldFinsetCardDef_2) (h_step_22998 : numberFieldMatrixCardDef)
    (h_step_20540 : numberFieldCardCoeffDef)
    (h_step_37446 : numberFieldMvpolyFinrankDef_120) (h_step_34336 : numberFieldFinrankDef_79) (h_step_22865 : numberFieldDef_24)
    (h_step_32770 : auxDef_2526)
    (h_step_36163 : auxDef_4551) (h_step_51826 : auxDef_14096)
    (h_step_12066 : auxDef_6467)
    (h_step_51907 : auxDef_6346) (h_step_55521 : auxDef_6413)
    (h_step_46443 : auxDef_10790)
    (h_step_55930 : auxDef_1444) (h_step_21142 : auxDef_8202)
    (h_step_44680 : complexDef_107)
    (h_step_45829 : auxDef_9834) (h_step_35592 : auxDef_8953)
    (hG : aux_sym_8606 G)
    (hT : AuxNs519 G 2 auxDef_12856)
    (hL : ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], AuxNs3331 g F →
      numberFieldPolyDef_16 F (aux_sym_1745 G 2) g) : AuxNs519 G 8 complexDef_174 := by
  have l₃ := aux_lem_6491 hG (by norm_num : 3 < 4)
  have l₄ := aux_lem_6491 hG (by norm_num : 4 < 5)
  have l₅ := aux_lem_6491 hG (by norm_num : 5 < 6)
  have a₄ : numberFieldDef_17 (aux_sym_1745 G 4) := fun g F _ _ hF =>
    h_step_22865 _ _ l₃ h_step_20540 F g
      (of_number_field_finrank_lem_4 h_step_46943 h_step_49310 h_step_34336 hG hT hF.1 (hL g F hF) 3 le_rfl)
  have a₅ := h_step_12066 _ _ l₄ a₄ (h_step_36163 _ _ l₃ h_step_10038)
    (h_step_51826 _ _ l₃ h_step_32770 h_step_37446)
  obtain ⟨-, -, hq, hd, -⟩ := hT 5 (by norm_num)
  have a₆ := h_step_46443 _ _ l₅ h_step_49310 (h_step_51907 _ _ l₄ h_step_22998) a₅
    (h_step_55521 _ _ l₄ h_step_37446 (hT 4 (by norm_num)).1) hd hq
  have a₇ := h_step_45829 _ _ (aux_lem_6491 hG (by norm_num : 6 < 7))
    (h_step_21142 h_step_51114) h_step_44680
      (h_step_55930 _ _ l₅ h_step_51114) a₆
  exact AuxNs519.aux_sym_302 hG 7 fun _ l => h_step_35592 _ _ l a₇

theorem aux_lem_31611 (h_step_44205 : auxDef_2934)
    (h_step_3308 : auxDef_5844)
    (h_step_50306 : auxDef_7752) (h_step_54960 : auxDef_12195)
    (h_step_52021 : auxDef_2522)
    (h_step_23492 : auxDef_14009) (hG : aux_sym_8606 G)
    (hF : AuxNs519 G 4 fun G' => complexDef_49 G' ∧ complexDistDef_3 G')
    (hC : AuxNs519 G 8 complexDef_174) :
    AuxNs5266 (aux_sym_1745 G 12) ∧ AuxNs3415 (aux_sym_1745 G 12) ∧
      AuxNs5092 (aux_sym_1745 G 12) ∧ AuxNs4697 (aux_sym_1745 G 12) := by
  have h₈ := hF 8 (by norm_num)
  have a₉ : AuxNs519 G 9 AuxNs5266 := AuxNs519.aux_sym_302 hG 8 fun _ l =>
    (h_step_50306 _).2
    (h_step_3308 _ _ l (h_step_44205 _ _ (aux_lem_6491 hG (by norm_num : 7 < 8))) h₈.1
      h₈.2 (hC 8 le_rfl))
  have a₁₀ : AuxNs519 G 10 AuxNs3415 :=
    AuxNs519.aux_sym_302 hG 9 fun _ l => h_step_54960 _ _ l (a₉ 9 le_rfl)
  have l := aux_lem_6491 hG (by norm_num : 10 < 12)
  exact ⟨a₉ 12 (by norm_num), a₁₀ 12 (by norm_num), h_step_52021 _ _ l (a₁₀ 10 le_rfl),
    h_step_23492 _ _ l (a₁₀ 10 le_rfl)⟩

end AuxNs3019.AuxNs1893
