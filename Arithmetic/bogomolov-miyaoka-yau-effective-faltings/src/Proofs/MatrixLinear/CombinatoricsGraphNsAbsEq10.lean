import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

namespace MatrixLinearNs2798

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : CoreArithmeticNs2644 K W N)

lemma abs_eq_lem_10 (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma finrank_submodule_le_lem (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma matrix_linear_eq_of_finrank_submodule_lem (IsConvexMeasureExistsPred82 : Z.CoreArithmeticNs134) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (val_fld_1682 : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := IsConvexMeasureExistsPred82.step ⊥ l bot_le (by simp [artinGaloisDef_56, val_fld_1682])
  have h2 := IsConvexMeasureExistsPred82.step l Q hl (by simp [artinGaloisDef_56, val_fld_1682, hQ]; norm_num)
  rw [IsConvexMeasureExistsPred82.bot.1, IsConvexMeasureExistsPred82.bot.2, sub_zero, sub_zero] at h1
  have hs := IsConvexMeasureExistsPred82.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, abs_eq_lem_10, finrank_submodule_le_lem] at h2 ⊢
  push_cast
  linarith

lemma sum_mem_lem_2 (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end MatrixLinearNs2798

theorem MatrixLinearNs2798 : IsMatrixLinearEqPred1892 := by
  intro hI K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82 Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z IsConvexMeasureExistsPred82
  have hh : 0 < Z.B Z.H Z.H := IsConvexMeasureExistsPred82.matrix_linear_eq_of_mvpoly_poly_lem_274.1
  set h := Z.B Z.H Z.H with h_step_hyp_46598
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX h_cont_hyp_184 m hm l hl E hE h_step_hyp_29762
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with h_step_hyp_54166
  clear_value Y
  have h_step_hyp_18690 : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := MatrixLinearNs2798.matrix_linear_eq_of_finrank_submodule_lem Z IsConvexMeasureExistsPred82 Q (l i) hQ (hl i).1 (hl i).2
    simp only [h_step_hyp_54166, hy]; linarith
  have h_step_hyp_7008 : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := IsConvexMeasureExistsPred82.pos (l i)
    simp only [h_step_hyp_54166, hT, map_sub, MatrixLinearNs2798.finrank_submodule_le_lem]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have h_le_hyp_2940 : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, MatrixLinearNs2798.sum_mem_lem_2 Z Q m hm l]
    simp [hD, h_step_hyp_54166]
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [h_step_hyp_45322]; positivity
  have htm : t * m = 1 := by
    rw [h_step_hyp_45322]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with h_step_hyp_43226
  clear_value S
  have h_le_hyp_12802 : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [h_le_hyp_2940, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, MatrixLinearNs2798.finrank_submodule_le_lem, h_step_hyp_43226, Finset.mul_sum, h_step_hyp_45322]
  have h_le_hyp_1790 : 0 ≤ Z.B Z.H E := (IsConvexMeasureExistsPred82.core_arithmetic_eq_lem_8186 E h_step_hyp_29762).2
  have h_step_hyp_5936 : |Z.B Z.H X| ≤ |a| := h_cont_hyp_184.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := h_step_hyp_43226 ▸ Finset.sum_le_sum fun i _ => h_step_hyp_7008 i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have det_eq_lem_132 : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have h_step_hyp_39484 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) h_step_hyp_5936 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, MatrixLinearNs2798.abs_eq_lem_10, MatrixLinearNs2798.finrank_submodule_le_lem, h_step_hyp_18690]
      rw [← h_step_hyp_45322]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b h_step_hyp_39484
  rw [← h_le_hyp_2940] at hq
  have h_sum_hyp_50 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := h_step_hyp_7008 i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, core_arithmetic_eq_lem_23628⟩ | ⟨h5, core_arithmetic_eq_lem_23628⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, h_step_hyp_43226]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have polynomial_rings_eq_lem_496 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (h_step_hyp_39484 j).1
  have h_step_hyp_29220 : ∑ j, b j ≤ R := by
    rw [h_sum_hyp_50, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs matrix_linear_exists_lem_1318
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have h_ne_zero_hyp_1862 : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ polynomial_rings_eq_lem_496 h_step_hyp_29220 2)
  have h_step_hyp_336 : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at h_ne_zero_hyp_1862
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have h_le_hyp_668 : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have h_step_hyp_35408 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [h_step_hyp_336, h_step_hyp_35408], ?_⟩
  have h_le_hyp_10500 : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST matrix_linear_exists_lem_1318
    have h_dvd_hyp_98 : t * (m * T) = (t * m) * T := by ring
    rw [h_dvd_hyp_98, htm, one_mul] at this; exact this
  rw [h_le_hyp_12802]
  linarith only [le_abs_self T, h_step_hyp_5936, le_abs_self (Z.B Z.H X), h_le_hyp_10500, h_le_hyp_668]

end Arithmetic2.Parshin.CombinatoricsGraphNs
