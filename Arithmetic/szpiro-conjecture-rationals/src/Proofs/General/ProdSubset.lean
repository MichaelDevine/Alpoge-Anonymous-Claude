module
public import Proofs.Measure.MeasureEnnrealFinset

@[expose] public section

namespace AuxNs3019.AuxNs2509

private lemma aux_subset_lem_172 (σ : ℤ) (X Z : ℝ) :
    auxDef_12425 σ X Z ⊆
      Set.Icc (-(⌈Z⌉₊ : ℤ)) ⌈Z⌉₊ ×ˢ Set.Icc (-(⌈X + 4 * Z⌉₊ : ℤ)) ⌈X + 4 * Z⌉₊ := by
  rintro ⟨A, B⟩ ⟨hpos, hX, aux_sym_5944⟩
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hD : |aux_sym_2112 A B| ≤ σ * aux_sym_2112 A B :=
    calc |aux_sym_2112 A B| ≤ |σ| * |aux_sym_2112 A B| :=
          le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hσ)
      _ = σ * aux_sym_2112 A B := by rw [← abs_mul, abs_of_pos hpos]
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
  have hB : |B| ≤ |aux_sym_2112 A B| + 4 * |A| ^ 3 := by
    have h_step_19903 : 27 * B ^ 2 = aux_sym_2112 A B - 4 * A ^ 3 := by unfold aux_sym_2112; ring
    have hsq : |B| ≤ B ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have h_step_32201 : -(4 * A ^ 3) ≤ 4 * |A| ^ 3 := by
      have := neg_abs_le (A ^ 3); rw [abs_pow] at this; linarith
    have := le_abs_self (aux_sym_2112 A B)
    linarith [sq_nonneg B]
  have hA' : ((|A| : ℤ) : ℝ) ≤ ⌈Z⌉₊ :=
    ((Int.cast_le.mpr hA).trans (by exact_mod_cast aux_sym_5944)).trans (Nat.le_ceil Z)
  have hB' : ((|B| : ℤ) : ℝ) ≤ ⌈X + 4 * Z⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((|aux_sym_2112 A B| : ℤ) : ℝ) ≤ X := (Int.cast_le.mpr hD).trans hX
    have h2 : ((|A| ^ 3 : ℤ) : ℝ) ≤ Z := by exact_mod_cast aux_sym_5944
    have h3 : ((|B| : ℤ) : ℝ) ≤ ((|aux_sym_2112 A B| + 4 * |A| ^ 3 : ℤ) : ℝ) := Int.cast_le.mpr hB
    push_cast at h1 h2 h3 ⊢
    linarith
  exact ⟨abs_le.mp (by exact_mod_cast hA'), abs_le.mp (by exact_mod_cast hB')⟩

theorem aux_lem_6842 : auxDef_2711 := fun σ X Z =>
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (aux_subset_lem_172 σ X Z)

end AuxNs3019.AuxNs2509
