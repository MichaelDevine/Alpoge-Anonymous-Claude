module
public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AbcStatement

theorem core_arithmetic_prop_lem_3764 (h_step_hyp_53104 : IsSumLePred70) (h_le_hyp_5486 : SchemesCurvesStruct278)
    (h_step_hyp_12012 : SchemesCurvesStruct112) (h_step_hyp_61088 : MatrixDetInjStruct2) (hLog : IsMatrixDetSumExistsPred8)
    (h_step_hyp_12358 : IsSchemesCurvesEqPred84) (h_step_hyp_14516 : SchemesCurvesStruct188) : SchemesCurvesStruct96 := by
  intro k _ _ V n hn Y hY F _ _ _
  obtain ⟨A, hA, hE⟩ := h_step_hyp_12358 h_step_hyp_53104 h_le_hyp_5486 h_step_hyp_12012 h_step_hyp_61088 hLog k V.SchemesCurvesStruct8 n Y hn hY F
  exact h_step_hyp_14516 k V F A hA hE

theorem core_arithmetic_prop_lem_2330 (h_step_hyp_58122 : IdealPrimeStruct36) (h_step_hyp_47918 : IsSchemesCurvesEqPred172)
    (hDiv : IdealPrimeStruct72) (h_le_hyp_8720 : PrimeSumStruct6) (h_step_hyp_8914 : SchemesCurvesStruct214)
    (h_step_hyp_4060 : IsSchemesCurvesEqPred50) : PrimeStruct98 :=
  h_step_hyp_4060 (h_step_hyp_47918 h_step_hyp_58122) hDiv h_le_hyp_8720 h_step_hyp_8914

theorem core_arithmetic_prop_lem_300 {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ} {S T : Set K}
    (hST : S ⊆ T) {ω : PluriForm k K n m} (hω : IsRegularOn k n m S ω) :
    IsRegularOn k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => hST (hc a), fun a e i => hST (hz a e i), rfl⟩

theorem core_arithmetic_prop_lem_938 (h_step_hyp_13192 : SchemesCurvesStruct88) (hMod : SchemesCurvesStruct152)
    (h_card_hyp_78 : PrimeStruct132) (h_step_hyp_4060 : PrimeStruct98) (h_mem_hyp_1824 : SchemesCurvesStruct96) :
    BombieriLang := by
  intro k _ _ V n hn h_step_hyp_14776 F _ _ _
  obtain ⟨hT, m, ω, h_step_hyp_26658, hω⟩ := h_step_hyp_14776
  obtain ⟨J, A, hA, hcov⟩ := h_step_hyp_13192 k V.SchemesCurvesStruct8 n hT (hMod k V)
  obtain ⟨Y, hY⟩ := h_card_hyp_78 k V.SchemesCurvesStruct8 (hMod k V) J A (fun j => (hA j).1) hcov
  refine h_mem_hyp_1824 k V n hn Y ⟨hT, m, ω, h_step_hyp_26658, fun i b q => ?_⟩ F
  obtain ⟨j, p, hp⟩ := hY b q
  exact core_arithmetic_prop_lem_300 hp (h_step_hyp_4060 k _ n m (A j) (hA j) hT (ω i) (hω i) p)

theorem core_arithmetic_prop_lem_2266 (hMod : SchemesCurvesStruct152) (InfPlacePrimeCardStruct : PrimeStruct158)
    (h_mem_hyp_1824 : SchemesCurvesStruct96) : SchemesCurvesStruct14 := by
  intro k _ _ V n hn h_step_hyp_14776 F _ _ _
  obtain ⟨hT, m, ω, h_step_hyp_26658, hω⟩ := h_step_hyp_14776
  obtain ⟨Y, hY⟩ := InfPlacePrimeCardStruct k V.SchemesCurvesStruct8 n m (n + 1) ω (hMod k V) hω
  exact h_mem_hyp_1824 k V n hn Y ⟨hT, m, ω, h_step_hyp_26658, hY⟩ F

theorem core_arithmetic_prop_lem_3176 (h_step_hyp_53104 : IsSumLePred70) (h_step_hyp_13192 : SchemesCurvesStruct88)
    (h_le_hyp_5486 : SchemesCurvesStruct278) (h_step_hyp_12012 : SchemesCurvesStruct112) (h_step_hyp_61088 : MatrixDetInjStruct2)
    (hLog : IsMatrixDetSumExistsPred8) (h_step_hyp_12358 : IsSchemesCurvesEqPred84) (h_step_hyp_14516 : SchemesCurvesStruct188)
    (hMod : SchemesCurvesStruct152) (h_card_hyp_78 : PrimeStruct132) (h_step_hyp_58122 : IdealPrimeStruct36)
    (h_step_hyp_47918 : IsSchemesCurvesEqPred172) (hDiv : IdealPrimeStruct72) (h_le_hyp_8720 : PrimeSumStruct6)
    (h_step_hyp_8914 : SchemesCurvesStruct214) (h_step_hyp_4060 : IsSchemesCurvesEqPred50) : BombieriLang :=
  core_arithmetic_prop_lem_938 h_step_hyp_13192 hMod h_card_hyp_78
    (core_arithmetic_prop_lem_2330 h_step_hyp_58122 h_step_hyp_47918 hDiv h_le_hyp_8720 h_step_hyp_8914 h_step_hyp_4060)
    (core_arithmetic_prop_lem_3764 h_step_hyp_53104 h_le_hyp_5486 h_step_hyp_12012 h_step_hyp_61088 hLog h_step_hyp_12358 h_step_hyp_14516)

end Arithmetic2.V.SchemeSetting
