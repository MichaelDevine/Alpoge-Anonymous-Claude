module
public import Proofs.Computability.CoprimeComputableFinset2
public import Proofs.Measure.MeasureEnnrealFinset

@[expose] public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

theorem aux_exists_lem_396 (h : aux_decl_844) : ∃ K : ℕ → ℕ, auxDef_907 K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem aux_exists_lem_119 (h : finsetCardDef_9) : ∃ C : ℕ → ℕ, coprimeFinsetCardDef_2 C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem aux_lem_11843 (h₁ : coprimeDef_23) (h₂ : auxDef_3439)
    (h₃ : auxDef_7735) (h₄ : auxDef_7480) (h₅ : auxDef_4584) (h₆ : cardDef_112)
    (h₇ : auxDef_9394) (h₈ : auxDef_8509) : auxDef_2299 :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem aux_lem_27449 (h : auxDef_2299) (h₆ : cardDef_112)
    (h₉ : auxDef_6026) (h₁₀ : AuxNs5925) (h₁₁ : auxDef_10067) : auxDef_5903 :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem aux_lem_3291 (h : auxDef_2299) (h' : auxDef_5903)
    (h₁₂ : auxDef_4863) (h₁₃ : auxDef_6160) : auxDef_12151 :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem aux_lem_32175 (h : auxDef_2299) (h₁ : measureDef_14)
    (h₂ : measureEnnrealDef_2) (h₃ : auxDef_1381) (h₄ : measureFinsetSumDef_2) (h₅ : auxDef_2711)
    (h₆ : auxDef_5846) (h₇ : finsetSumDef_93) (h₈ : finsetSumDef_56)
    (h₉ : auxDef_4755) (h₁₀ : auxDef_13198) (h₁₁ : auxDef_2473) :
    auxDef_9931 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem aux_lem_25724 (h : auxDef_2299) : auxDef_12561 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := aux_exists_lem_396 hA
  obtain ⟨C, hC⟩ := aux_exists_lem_119 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨auxDef_11723 K C n, fun X Z hX aux_sym_5944 S hS => (h K C hK hC n X Z hX aux_sym_5944 S hS).trans ?_⟩
  gcongr

theorem aux_lem_10418 (h : auxDef_5903) : auxDef_7423 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := aux_exists_lem_396 hA
  obtain ⟨C, hC⟩ := aux_exists_lem_119 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨auxDef_11053 (auxDef_11723 K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem aux_lem_21238 (h : auxDef_12151) : auxDef_13588 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := aux_exists_lem_396 hA
  obtain ⟨C, hC⟩ := aux_exists_lem_119 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨auxDef_12471 (auxDef_11723 K C) (auxDef_11053 (auxDef_11723 K C)) n,
    fun X Z hX aux_sym_5944 S hS => (h K C hK hC n X Z hX aux_sym_5944 S hS).trans ?_⟩
  gcongr

theorem aux_lem_6338 (h : auxDef_9931) : auxDef_5034 := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := aux_exists_lem_396 hA
  obtain ⟨C, hC⟩ := aux_exists_lem_119 hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨auxDef_10586 (auxDef_11723 K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end AuxNs3019.AuxNs2509
