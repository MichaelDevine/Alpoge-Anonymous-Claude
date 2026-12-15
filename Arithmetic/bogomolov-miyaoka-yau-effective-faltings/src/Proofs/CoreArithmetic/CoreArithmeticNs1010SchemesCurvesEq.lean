import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.CoreArithmeticNs1010

open CoreArithmeticNs3662
open scoped NNReal Classical

theorem schemes_curves_eq_lem_248 {s : ℕ} (t : Fin s → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m, 0 ≤ m ∧ m < ρ ∧ ∀ ρ', m < ρ' → ρ' ≤ ρ → ∀ l, (t l < ρ' ↔ t l < ρ) := by
  rcases (Finset.univ.filter fun l => t l < ρ).eq_empty_or_nonempty with hS | hS
  · refine ⟨0, le_rfl, hρ, fun ρ' _ h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    have hl : l ∈ Finset.univ.filter fun l => t l < ρ := by simp [h]
    rw [hS] at hl
    simp at hl
  · obtain ⟨l₀, hl₀, hmax⟩ := (Finset.univ.filter fun l => t l < ρ).exists_max_image t hS
    refine ⟨max 0 (t l₀), le_max_left _ _, max_lt hρ (Finset.mem_filter.1 hl₀).2,
      fun ρ' h0 h1 l => ⟨fun h => lt_of_lt_of_le h h1, fun h => ?_⟩⟩
    exact lt_of_le_of_lt ((hmax l (by simp [h])).trans (le_max_right _ _)) h0

theorem prod_ne_zero_lem_50 {F : Set ℝ} (hF : F.Finite) {a ρ : ℝ} (h : a < ρ) : ∃ ρ', a < ρ' ∧ ρ' < ρ ∧ ρ' ∉ F := by
  obtain ⟨x, hx, hxF⟩ := ((Set.Ioo_infinite h).sdiff hF).nonempty
  exact ⟨x, hx.1, hx.2, hxF⟩

end Arithmetic2.Parshin.Val.CoreArithmeticNs1010

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_8128 : IsArtinGaloisEqPred1576 := by
  intro h_step_hyp_6654 formHeight h_step_hyp_53560 h_step_hyp_32792 k K _ _ _ _ X s b hb β η hη u hfin hlv h_step_hyp_52952
  obtain ⟨h_step_hyp_1454, -⟩ := h_step_hyp_6654 k K X s b hb η hη
  obtain ⟨-, -, -, h_step_hyp_18170⟩ := formHeight k K X s b hb η hη
  rw [h_step_hyp_18170 u]
  refine h_step_hyp_32792 k β s b (fun i => matrixLinearDef_666 X (b i) η) u hb.inj h_step_hyp_1454 ?_ ?_ hlv h_step_hyp_52952
  · intro i j
    rcases eq_or_lt_of_le (zero_le : 0 ≤ β (b i - b j)) with h0 | h0
    · rw [← h0, mul_zero]
      exact zero_le_one
    · by_contra hcon
      replace hcon := not_le.1 hcon
      have hρ : (0 : ℝ) < β (b i - b j) := by exact_mod_cast h0
      have hA : 1 < (β (∑ l with β (b l - b i) < β (b i - b j), matrixLinearDef_666 X (b l) η) : ℝ) * β (b i - b j) := by
        exact_mod_cast hcon
      have h_ne_zero_hyp_1938 : (0 : ℝ) < β (∑ l with β (b l - b i) < β (b i - b j), matrixLinearDef_666 X (b l) η) := by
        refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h => ?_
        rw [← h, zero_mul] at hA
        exact absurd hA (by norm_num)
      have hinv : 1 / (β (∑ l with β (b l - b i) < β (b i - b j), matrixLinearDef_666 X (b l) η) : ℝ) < β (b i - b j) := by
        rw [div_lt_iff₀ h_ne_zero_hyp_1938]
        linarith
      obtain ⟨m, hm0, h_step_hyp_50124, hm⟩ := CoreArithmeticNs1010.schemes_curves_eq_lem_248 (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := CoreArithmeticNs1010.prod_ne_zero_lem_50 (hfin i) (max_lt h_step_hyp_50124 hinv)
      have h_le_hyp_10960 : 0 < ρ' := hm0.trans_lt ((le_max_left _ _).trans_lt h1)
      have hgs : subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨h_le_hyp_10960, h⟩
      have key := (h_step_hyp_53560 k K X s b hb β η hη (b i) ρ' h_le_hyp_10960).1
      have h_eq_hyp_1016 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => β (b l - b i) < β (b i - b j) :=
        Finset.filter_congr fun l _ => (hm ρ' ((le_max_left _ _).trans_lt h1) h2.le l).trans NNReal.coe_lt_coe
      rw [h_eq_hyp_1016] at key
      have h4 : 1 < ρ' * β (∑ l with β (b l - b i) < β (b i - b j), matrixLinearDef_666 X (b l) η) :=
        (div_lt_iff₀ h_ne_zero_hyp_1938).1 ((le_max_right _ _).trans_lt h1)
      linarith
  · intro i ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · rw [Finset.sum_eq_zero fun l hl =>
        absurd (Finset.mem_filter.1 hl).2 (not_lt.2 (hρ.trans (NNReal.coe_nonneg _)))]
      simp
    · obtain ⟨m, hm0, h_step_hyp_50124, hm⟩ := CoreArithmeticNs1010.schemes_curves_eq_lem_248 (fun l => (β (b l - b i) : ℝ)) hρ
      obtain ⟨ρ', h1, h2, h3⟩ := CoreArithmeticNs1010.prod_ne_zero_lem_50 (hfin i) h_step_hyp_50124
      have h_le_hyp_10960 : 0 < ρ' := hm0.trans_lt h1
      have hgs : subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η (b i) ρ' < 1 := lt_of_not_ge fun h => h3 ⟨h_le_hyp_10960, h⟩
      have key := (h_step_hyp_53560 k K X s b hb β η hη (b i) ρ' h_le_hyp_10960).2
      have h_eq_hyp_1016 : (Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ') =
          Finset.univ.filter fun l => (β (b l - b i) : ℝ) < ρ :=
        Finset.filter_congr fun l _ => hm ρ' h1 h2.le l
      rw [h_eq_hyp_1016] at key
      exact_mod_cast key.trans_lt hgs

end Arithmetic2.Parshin.Val
