import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

namespace aux_sym_3472

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem aux_lem_238 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem aux_eq_lem_121 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem aux_decl_437 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, aux_lem_238, aux_eq_lem_121]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end aux_sym_3472

theorem aux_sym_3472 : auxDef_5345 := by
  intro hI hS K W N _ _ _ _ _ Z aux_sym_5944 Q hQ hD h_step_21151
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z aux_sym_5944
  obtain ⟨C, hC, hSp⟩ := hS K W N Z aux_sym_5944 Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := aux_sym_5944.aux_sym_5331.1
  by_contra h_step_24159
  have hcon := not_le.mp h_step_24159
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have h_step_37181 : 0 < Z.B Z.H (Z.c Q) := by
    rcases h_step_21151.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.aux_sym_7037 (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (aux_sym_5944.aux_sym_3640 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.aux_sym_7037 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, h_step_43303, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 h_step_43303 h_step_37181.le]
  have h_step_17911 : Z.aux_sym_7037 (Z.c Q - Z.c Q) := by simpa using aux_sym_5944.zero
  have h_step_54662 : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, h_step_17911, h_step_21151, rfl⟩
  have aux_sym_8036 : S.Nonempty := ⟨_, h_step_54662⟩
  have h_step_25146 : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) h_step_37181
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have aux_sym_9197 : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg aux_sym_9197)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) aux_sym_9197)) (div_pos h_step_25146 hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ aux_sym_9197).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ aux_sym_9197).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have h_step_54125 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, h_step_43303, h_step_49761, h_step_11082⟩ : ∃ P, Z.aux_sym_7037 (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have h_step_44197 : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup aux_sym_8036 (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, h_step_17911, h_step_21151, le_rfl, by linarith⟩
  have h_step_22366 : 0 < Z.B P P := lt_of_lt_of_le hD h_step_49761
  have h_step_36870 := hadm P hP
  have h_step_150 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ h_step_37181]
    linarith only [h_step_150, mul_le_mul_of_nonneg_left h_step_36870 h_step_43303, mul_le_mul_of_nonneg_left h_step_49761 hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he h_step_22366 h_step_43303
  obtain ⟨X, h_step_37235⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [h_step_37235]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have h_step_26865 : Z.B X X = Z.B P P / 36 := by
    rw [h_step_37235]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have h_step_37984 : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [h_step_37235]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_step_43411 : Z.B P X = Z.B P P / 6 := by
    rw [h_step_37235]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_step_22655 : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [h_step_26865]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := aux_sym_5944.two Q X hQ hfX h_step_22655
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', h_step_46668, h_step_42277, h_step_32515, h_step_18772⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.aux_sym_7037 ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, h_step_26865, ?_, h_step_43411.le, ?_⟩
      · rw [h_step_37984, abs_le]; constructor <;> linarith
      · have := aux_sym_5944.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact h_step_26865
      · rw [map_neg, h_step_37984, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, h_step_43411]; linarith
      · have := aux_sym_5944.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, h_step_24047⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← h_step_24047] at h_step_18772
  obtain ⟨h_step_266, h_step_45991⟩ := hSp X' (by rw [h_step_46668]; positivity) h_step_42277 m hm l hl E h_step_24047 h_step_18772
  have h_step_36498 : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [h_step_24047]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have h_step_29033 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact aux_sym_5944.add _ _ hP (aux_sym_5944.smul _ _ h_step_54125.le h_step_18772)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left h_step_45991 hx0.le, hx3, hLP]
  have aux_sym_4200 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := aux_sym_5944.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [aux_sym_4200, h_step_29033, h_step_11082, mul_le_mul_of_nonneg_left h_step_266 (sq_nonneg (x : ℝ))]
  have h_step_21711 : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have h_step_37784 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [h_step_36498, h_step_21711, h_step_32515]
    exact mul_lt_mul_of_pos_left hlt h_step_37784
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, h_step_23456⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have h_step_41581 : Z.aux_sym_7037 (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [h_step_23456, smul_sub]; abel
    rw [this]; exact aux_sym_5944.smul _ _ (by norm_num) hP
  have h1 := aux_sym_5944.step ⊥ (l i) bot_le (by rw [aux_sym_332, (hl i).2, finrank_bot]; norm_num)
  have h2 := aux_sym_5944.step (l i) Q (hl i).1 (by rw [aux_sym_332, (hl i).2, hQ]; norm_num)
  rw [aux_sym_5944.bot.1, aux_sym_5944.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have aux_sym_7098 := aux_sym_5944.symm (Z.c Q) (Z.c (l i))
  have h_step_23329 : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [h_step_23456, aux_sym_3472.aux_decl_437 Z.B aux_sym_5944.symm]
  have h_step_44540 : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [h_step_23456]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have aux_sym_10464 : 0 < Z.B T T := by rw [h_step_23329]; linarith only [h1, h2, aux_sym_7098, hi, h_step_49761, hx1]
  have h_step_23816 : 0 ≤ Z.B P T := by rw [h_step_44540]; linarith only [hi, h_step_49761, hx2]
  have h_step_48527 : 0 < Z.B Z.f T := hcone P T h_step_22366 hfP aux_sym_10464 h_step_23816
  have := aux_sym_5944.line (l i) T (hl i).2 h_step_41581 h_step_48527
  linarith only [this, aux_sym_10464]

end aux_sym_5167.AuxNs6225.aux_sym_25
