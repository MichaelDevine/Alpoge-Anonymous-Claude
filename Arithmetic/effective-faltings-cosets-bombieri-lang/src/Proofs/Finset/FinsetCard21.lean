module
public import Proofs.Polynomial.PolyComplexNorm4
public import Proofs.Finset.FinsetCardLe11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011.AuxNs3439

open aux_sym_5167.AuxNs6011.AuxNs863

theorem aux_lem_30009 : finsetCardDef_23 := by
  intro P η l₀ M hη h_step_29774 hP X
  classical
  set K := 2 * (l₀ + 1) with h_step_23840
  set X₀ := 2 * M + 2 with h_step_53333
  have h_step_44749 : (auxDef_2543 l₀ M : ℝ) = 20 * (K : ℝ) + 2 * X₀ := by
    simp only [h_step_23840, h_step_53333, auxDef_2543]; push_cast; ring
  rw [h_step_44749]
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    have hC : (0 : ℝ) ≤ 20 * (K : ℝ) + 2 * X₀ := by positivity
    rcases Nat.eq_zero_or_pos X with rfl | hpos
    · have h0 : (1 - η) ≠ 0 := by linarith
      simp [Real.zero_rpow h0]
    have aux_sym_3753 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - η) :=
      Real.one_le_rpow (by exact_mod_cast hpos) (by linarith)
    by_cases hX : X < X₀
    · have h1 : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤ X := by
        have : {m ∈ Finset.Icc 1 X | P m}.card ≤ X :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      have h2 : (X : ℝ) ≤ X₀ := by exact_mod_cast hX.le
      have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      have h_step_54353 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
      nlinarith
    · replace hX := not_lt.1 hX
      have hY : X / 2 < X := Nat.div_lt_self hpos (by norm_num)
      have hsplit : {m ∈ Finset.Icc 1 X | P m} ⊆
          {m ∈ Finset.Icc 1 (X / 2) | P m} ∪ {m ∈ Finset.Icc (X / 2 + 1) X | P m} := by
        intro m hm
        have hm' := Finset.mem_filter.1 hm
        have h_step_24723 := Finset.mem_Icc.1 hm'.1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        by_cases h : m ≤ X / 2
        · exact Or.inl ⟨⟨h_step_24723.1, h⟩, hm'.2⟩
        · exact Or.inr ⟨⟨by omega, h_step_24723.2⟩, hm'.2⟩
      have aux_sym_8976 := ih (X / 2) hY
      have aux_sym_10764 := finset_card_le_lem_86 P η l₀ M hη h_step_29774 hP (X := X) hX
      have h_step_6520 := aux_le_lem_4842 h_step_29774 X
      have hcard : ({m ∈ Finset.Icc 1 X | P m}.card : ℝ) ≤
          {m ∈ Finset.Icc 1 (X / 2) | P m}.card + {m ∈ Finset.Icc (X / 2 + 1) X | P m}.card := by
        exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      have aux_sym_5406 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - η) := by positivity
      calc ({m ∈ Finset.Icc 1 X | P m}.card : ℝ)
          ≤ (20 * (K : ℝ) + 2 * X₀) * ((X / 2 : ℕ) : ℝ) ^ (1 - η) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (3 / 4 * (X : ℝ) ^ (1 - η)) + 5 * (K : ℝ) * (X : ℝ) ^ (1 - η) := by
            gcongr
        _ ≤ (20 * (K : ℝ) + 2 * X₀) * (X : ℝ) ^ (1 - η) := by nlinarith

end aux_sym_5167.AuxNs6011.AuxNs3439
