import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace CombinatoricsGraphNs350

variable {N : Type} [AddCommGroup N] [Module ℚ N]

theorem abs_eq_lem_10 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B (q • u) v = (q : ℝ) * B u v := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

theorem finrank_submodule_le_lem (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (q : ℚ) (u v : N) : B u (q • v) = (q : ℝ) * B u v := by
  rw [map_smul, Rat.smul_def]

theorem sumProdDef (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ u v, B u v = B v u) (P c D : N) :
    B ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) ((1 / 2 : ℚ) • P + c - (1 / 2 : ℚ) • D) =
      B P P / 4 + B P c - B P D / 2 + B c c - B c D + B D D / 4 := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, abs_eq_lem_10, finrank_submodule_le_lem]
  rw [hs c P, hs D P, hs D c]
  push_cast
  ring

end CombinatoricsGraphNs350

theorem CombinatoricsGraphNs350 : IsMatrixLinearEqPred710 := by
  intro hI hS K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82 Q hQ hD h_step_hyp_23864
  obtain ⟨he, hidx, hcone, -⟩ := hI K W N Z IsConvexMeasureExistsPred82
  obtain ⟨C, hC, hSp⟩ := hS K W N Z IsConvexMeasureExistsPred82 Q (Z.B Z.H (Z.c Q)) hQ
  have hh : 0 < Z.B Z.H Z.H := IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1
  by_contra h_step_hyp_27318
  have hcon := not_le.mp h_step_hyp_27318
  have hix : ∀ P, Z.B Z.H Z.H * Z.B P P ≤ Z.B Z.H P ^ 2 := fun P => by
    simpa using hidx 0 le_rfl P
  have h_lt_hyp_1528 : 0 < Z.B Z.H (Z.c Q) := by
    rcases h_step_hyp_23864.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := hix (Z.c Q)
      rw [← h1] at this
      linarith only [this, mul_pos hh hD]
  have hadm : ∀ P, Z.EffectiveForm (Z.c Q - P) →
      Z.B Z.H P ≤ Z.B Z.H (Z.c Q) := fun P hP => by
    have := (IsConvexMeasureExistsPred82.core_arithmetic_eq_lem_8186 _ hP).2
    simp only [map_sub] at this
    linarith
  obtain ⟨S, hSd⟩ : ∃ S : Set ℝ,
      S = {r | ∃ P, Z.EffectiveForm (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧ r = Z.B P P} := ⟨_, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Z.B Z.H (Z.c Q) ^ 2 / Z.B Z.H Z.H, ?_⟩
    rintro r hr
    rw [hSd] at hr
    obtain ⟨P, hP, h_le_hyp_12056, rfl⟩ := hr
    have h1 := hadm P hP
    have h2 := hix P
    rw [le_div_iff₀ hh]
    linarith only [h2, mul_le_mul h1 h1 h_le_hyp_12056 h_lt_hyp_1528.le]
  have h_step_hyp_20254 : Z.EffectiveForm (Z.c Q - Z.c Q) := by simpa using IsConvexMeasureExistsPred82.zero
  have h_submodule_mem_hyp_80 : Z.B (Z.c Q) (Z.c Q) ∈ S := by rw [hSd]; exact ⟨Z.c Q, h_step_hyp_20254, h_step_hyp_23864, rfl⟩
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨_, h_submodule_mem_hyp_80⟩
  have h_lt_hyp_998 : 0 < Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    div_pos (mul_pos hh hD) h_lt_hyp_1528
  have hg : 0 < 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) := by linarith
  have val_fld_5610 : 0 < 3 * (C + 1) := by linarith
  obtain ⟨x, hx0, hxr⟩ := exists_rat_btwn (lt_min (lt_min (div_pos hg val_fld_5610)
    (div_pos (by linarith : 0 < 2 * Z.B (Z.c Q) (Z.c Q)) val_fld_5610)) (div_pos h_lt_hyp_998 hC))
  have hx1 : (x : ℝ) * (3 * (C + 1)) ≤ 3 * Z.ch Q - Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ val_fld_5610).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hx2 : (x : ℝ) * (3 * (C + 1)) ≤ 2 * Z.B (Z.c Q) (Z.c Q) :=
    (le_div_iff₀ val_fld_5610).mp (hxr.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hx3 : (x : ℝ) * C ≤ Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) :=
    (le_div_iff₀ hC).mp (hxr.le.trans (min_le_right _ _))
  have h_ne_zero_hyp_2016 : (0 : ℚ) < x := by exact_mod_cast hx0
  obtain ⟨P, hP, h_le_hyp_12056, h_step_hyp_56208, h_step_hyp_12552⟩ : ∃ P, Z.EffectiveForm (Z.c Q - P) ∧ 0 ≤ Z.B Z.H P ∧
      Z.B (Z.c Q) (Z.c Q) ≤ Z.B P P ∧ sSup S - (x : ℝ) ^ 2 < Z.B P P := by
    have h_lt_hyp_1834 : 0 < (x : ℝ) ^ 2 := pow_pos hx0 2
    obtain ⟨r, hr, hlt⟩ :=
      exists_lt_of_lt_csSup coeff_ne_zero_of_val_lem (show sSup S - (x : ℝ) ^ 2 < sSup S by linarith)
    rw [hSd] at hr
    obtain ⟨P0, h0, h1, rfl⟩ := hr
    by_cases hc : Z.B (Z.c Q) (Z.c Q) ≤ Z.B P0 P0
    · exact ⟨P0, h0, h1, hc, hlt⟩
    · exact ⟨Z.c Q, h_step_hyp_20254, h_step_hyp_23864, le_rfl, by linarith⟩
  have h_lt_hyp_882 : 0 < Z.B P P := lt_of_lt_of_le hD h_step_hyp_56208
  have h_eq_hyp_6388 := hadm P hP
  have h_mem_hyp_10 := hix P
  have hLP : Z.B Z.H Z.H * Z.B (Z.c Q) (Z.c Q) / Z.B Z.H (Z.c Q) ≤ Z.B Z.H P := by
    rw [div_le_iff₀ h_lt_hyp_1528]
    linarith only [h_mem_hyp_10, mul_le_mul_of_nonneg_left h_eq_hyp_6388 h_le_hyp_12056, mul_le_mul_of_nonneg_left h_step_hyp_56208 hh.le]
  have hfP : 0 < Z.B Z.f P := hcone Z.H P hh he h_lt_hyp_882 h_le_hyp_12056
  obtain ⟨X, h_mem_hyp_2866⟩ : ∃ X : N, X = (1 / 6 : ℚ) • P := ⟨_, rfl⟩
  have hfX : 0 < Z.B Z.f X := by
    rw [h_mem_hyp_2866]; simp only [map_smul, Rat.smul_def]; push_cast; linarith
  have h_step_hyp_30444 : Z.B X X = Z.B P P / 36 := by
    rw [h_mem_hyp_2866]; simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]; push_cast; ring
  have h_cont_hyp_184 : Z.B Z.H X = Z.B Z.H P / 6 := by
    rw [h_mem_hyp_2866]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_eq_hyp_7576 : Z.B P X = Z.B P P / 6 := by
    rw [h_mem_hyp_2866]; simp only [map_smul, Rat.smul_def]; push_cast; ring
  have h_exists_hyp_196 : Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X := by rw [h_step_hyp_30444]; linarith
  obtain ⟨m, hm, l, hl, hE⟩ := IsConvexMeasureExistsPred82.two Q X hQ hfX h_exists_hyp_196
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨X', h_step_hyp_52712, h_step_hyp_47780, h_step_hyp_36836, h_step_hyp_21230⟩ : ∃ X' : N, Z.B X' X' = Z.B P P / 36 ∧
      |Z.B Z.H X'| ≤ Z.B Z.H (Z.c Q) ∧ Z.B P X' ≤ Z.B P P / 6 ∧
      Z.EffectiveForm ((m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X') := by
    rcases hE with hE | hE
    · refine ⟨X, h_step_hyp_30444, ?_, h_eq_hyp_7576.le, ?_⟩
      · rw [h_cont_hyp_184, abs_le]; constructor <;> linarith
      · have := IsConvexMeasureExistsPred82.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
    · refine ⟨-X, ?_, ?_, ?_, ?_⟩
      · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact h_step_hyp_30444
      · rw [map_neg, h_cont_hyp_184, abs_neg, abs_le]; constructor <;> linarith
      · rw [map_neg, h_eq_hyp_7576]; linarith
      · have := IsConvexMeasureExistsPred82.smul (m : ℚ)⁻¹ _ (by positivity) hE
        convert this using 1
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        abel
  obtain ⟨E, h_tot_deg_le_hyp_34⟩ : ∃ E : N, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X' :=
    ⟨_, rfl⟩
  rw [← h_tot_deg_le_hyp_34] at h_step_hyp_21230
  obtain ⟨h_step_hyp_336, h_le_hyp_12802⟩ := hSp X' (by rw [h_step_hyp_52712]; positivity) h_step_hyp_47780 m hm l hl E h_tot_deg_le_hyp_34 h_step_hyp_21230
  have h_ne_zero_hyp_1314 : Z.B P E = ((m : ℝ))⁻¹ * ∑ i, Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 + Z.B P X' := by
    rw [h_tot_deg_le_hyp_34]; simp only [map_add, map_sub, map_smul, map_sum, Rat.smul_def]; push_cast; ring
  have h_step_hyp_32942 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) ≤ sSup S := by
    apply le_csSup hbdd
    rw [hSd]
    refine ⟨P - x • E, ?_, ?_, rfl⟩
    · have : Z.c Q - (P - x • E) = (Z.c Q - P) + x • E := by abel
      rw [this]; exact IsConvexMeasureExistsPred82.add _ _ hP (IsConvexMeasureExistsPred82.smul _ _ h_ne_zero_hyp_2016.le h_step_hyp_21230)
    · simp only [map_sub, map_smul, Rat.smul_def]
      linarith only [mul_le_mul_of_nonneg_left h_le_hyp_12802 hx0.le, hx3, hLP]
  have matrix_linear_eq_lem_5150 : Z.B (P - (x : ℚ) • E) (P - (x : ℚ) • E) =
      Z.B P P - 2 * x * Z.B P E + x ^ 2 * Z.B E E := by
    have := IsConvexMeasureExistsPred82.symm E P
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
    rw [this]; ring
  have key : 0 < (x : ℝ) * (2 * Z.B P E + x * (C + 1)) := by
    linarith only [matrix_linear_eq_lem_5150, h_step_hyp_32942, h_step_hyp_12552, mul_le_mul_of_nonneg_left h_step_hyp_336 (sq_nonneg (x : ℝ))]
  have h_lt_hyp_866 : 0 < 2 * Z.B P E + x * (C + 1) := pos_of_mul_pos_right key hx0.le
  have h_le_hyp_10594 : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i : Fin m, (Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2) <
      ∑ i, Z.B P (Z.c (l i)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, Z.B P (Z.c (l i)) = m * ((m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i))) := by
      field_simp
    rw [this]
    have hlt : Z.B P (Z.c Q) / 2 - Z.B P P / 6 - x * (C + 1) / 2 <
        (m : ℝ)⁻¹ * ∑ i, Z.B P (Z.c (l i)) := by
      linarith only [h_ne_zero_hyp_1314, h_lt_hyp_866, h_step_hyp_36836]
    exact mul_lt_mul_of_pos_left hlt h_le_hyp_10594
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  obtain ⟨T, h_step_hyp_26526⟩ : ∃ T : N, T = (1 / 2 : ℚ) • P + Z.c (l i) - (1 / 2 : ℚ) • Z.c Q := ⟨_, rfl⟩
  have h_step_hyp_47060 : Z.EffectiveForm (Z.c (l i) - T) := by
    have : Z.c (l i) - T = (1 / 2 : ℚ) • (Z.c Q - P) := by rw [h_step_hyp_26526, smul_sub]; abel
    rw [this]; exact IsConvexMeasureExistsPred82.smul _ _ (by norm_num) hP
  have h1 := IsConvexMeasureExistsPred82.step ⊥ (l i) bot_le (by rw [artinGaloisDef_56, (hl i).2, finrank_bot]; norm_num)
  have h2 := IsConvexMeasureExistsPred82.step (l i) Q (hl i).1 (by rw [artinGaloisDef_56, (hl i).2, hQ]; norm_num)
  rw [IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2, sub_zero, sub_zero] at h1
  simp only [map_sub, LinearMap.sub_apply] at h2
  have witt_subspace_eq_lem_2272 := IsConvexMeasureExistsPred82.symm (Z.c Q) (Z.c (l i))
  have h_step_hyp_26376 : Z.B T T = Z.B P P / 4 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 +
      Z.B (Z.c (l i)) (Z.c (l i)) - Z.B (Z.c (l i)) (Z.c Q) + Z.B (Z.c Q) (Z.c Q) / 4 := by
    rw [h_step_hyp_26526, CombinatoricsGraphNs350.sumProdDef Z.B IsConvexMeasureExistsPred82.symm]
  have h_step_hyp_50318 : Z.B P T = Z.B P P / 2 + Z.B P (Z.c (l i)) - Z.B P (Z.c Q) / 2 := by
    rw [h_step_hyp_26526]; simp only [map_add, map_sub, map_smul, Rat.smul_def]; push_cast; ring
  have val_fld_6406 : 0 < Z.B T T := by rw [h_step_hyp_26376]; linarith only [h1, h2, witt_subspace_eq_lem_2272, hi, h_step_hyp_56208, hx1]
  have h_mvpoly_poly_hyp_68 : 0 ≤ Z.B P T := by rw [h_step_hyp_50318]; linarith only [hi, h_step_hyp_56208, hx2]
  have h_prime_spectrum_val_lt_hyp : 0 < Z.B Z.f T := hcone P T h_lt_hyp_882 hfP val_fld_6406 h_mvpoly_poly_hyp_68
  have := IsConvexMeasureExistsPred82.line (l i) T (hl i).2 h_step_hyp_47060 h_prime_spectrum_val_lt_hyp
  linarith only [this, val_fld_6406]

end Arithmetic2.Parshin.CombinatoricsGraphNs
