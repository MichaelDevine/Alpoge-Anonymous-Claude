import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module

namespace CoreArithmeticNs358

theorem sum_le_lem_1382 (d a : ℕ → ℝ) {k J : ℕ} (h_le_hyp_7752 : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ h_le_hyp_7752] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem abs_sum_le_lem_134 (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem mvpoly_poly_card_le_lem_34 {la matrixLinearDef_800 h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * matrixLinearDef_800 ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    matrixLinearDef_800 ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|matrixLinearDef_800 / 2 + h * g| + |la|) / (matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|matrixLinearDef_800 / 2 + h * g| + |la|) / (matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h_step_hyp_45270 : |matrixLinearDef_800 / 2 + h * g| + |la| < m * (matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|matrixLinearDef_800 / 2 + h * g| + |la|) / (matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (matrixLinearDef_800 / 2 + h * g)) ≤ m * |matrixLinearDef_800 / 2 + h * g| := by
    nlinarith [neg_le_abs (matrixLinearDef_800 / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|matrixLinearDef_800 / 2 + h * g| + |la|) < m * (m * (matrixLinearDef_800 / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left h_step_hyp_45270 (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] {t : Ω}

theorem core_arithmetic_eq_lem_18556 (X : Frame Ω F) (hK : ArtinGaloisStruct278) (n j : ℤ) (x : Place Ω F) :
    (n • X.K + -Finsupp.single x j).deg_ne_lem = n * (2 * genus Ω F - 2) - j := by
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_eq_lem_5160, SchemesCurvesNs8.matrix_linear_le_lem_708, hK Ω F X]
  simp [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index]
  ring

theorem core_arithmetic_ne_lem_160 (val_fld_4704 : LinearRecurrenceNs64) (X : Frame Ω F) (x : Place Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (genus Ω F : ℤ) ≤ n * (2 * genus Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := val_fld_4704.val_fld_6142 Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [core_arithmetic_eq_lem_18556 X val_fld_4704.val_fld_2456]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change matrixDef_200 Ω _ = matrixDef_200 Ω _ at heq
  rw [heq] at h
  omega

theorem core_arithmetic_eq_zero_lem_338 (val_fld_4704 : LinearRecurrenceNs64) (h_step_hyp_56582 : FinrankSubmoduleStruct6) (hB : CoreArithmeticValuesNs L t) (C : AbelianHeightsStateNs L F t) {n : ℤ}
    (combinatoricsGraphDef_90 : MatrixLinearLocalNs (C.ν n) (C.X.R n 0)) (x : Place Ω F) (J : ℕ)
    (matrix_eq_zero_lem_168 : n * (2 * genus Ω F - 2) < J) : matrix_linear_le_lem_12 C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show matrixDef_200 Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact val_fld_4704.val_fld_1184 Ω F _ (by rw [core_arithmetic_eq_lem_18556 C.X val_fld_4704.val_fld_2456]; linarith)
  unfold matrix_linear_le_lem_12
  rw [h0]
  exact (h_step_hyp_56582 L Ω t hB F (C.ν n) (C.X.R n 0) 0 combinatoricsGraphDef_90).1

end CoreArithmeticNs358

open CoreArithmeticNs358 in
theorem core_arithmetic_eq_lem_5492 : IsMatrixLinearEqPred484 := by
  intro val_fld_4704 matrixLinearDef_1052 h_step_hyp_37044 h_step_hyp_56582 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply mvpoly_poly_card_le_lem_34 (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have combinatoricsGraphDef_90 := (matrixLinearDef_1052 L Ω F t hB hg C n hn2).1
  have h_eq_hyp_3360 := (h_step_hyp_37044 L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((genus Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have core_arithmetic_exists_lem_630 : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      matrix_linear_le_lem_12 C n (Finsupp.single x (j : ℤ)) - matrix_linear_le_lem_12 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have h_eq_hyp_7536 := sum_le_lem_1382 (fun j : ℕ => matrix_linear_le_lem_12 C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * genus Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using core_arithmetic_exists_lem_630 j (core_arithmetic_ne_lem_160 val_fld_4704 C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [matrix_linear_le_lem_12, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (core_arithmetic_exists_lem_630 j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have h_norm_le_hyp_172 := core_arithmetic_eq_zero_lem_338 val_fld_4704 h_step_hyp_56582 hB C combinatoricsGraphDef_90 x (k + 2 * genus Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at h_eq_hyp_7536
  rw [h_norm_le_hyp_172, ← Finset.sum_mul, abs_sum_le_lem_134] at h_eq_hyp_7536
  have witt_subspace_eq_zero_lem_174 : matrix_linear_le_lem_12 C n 0 = submoduleDef_78 (C.ν n) (C.X.R n 0) := by simp [matrix_linear_le_lem_12]
  rw [witt_subspace_eq_zero_lem_174, h_eq_hyp_3360] at h_eq_hyp_7536
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have h_le_hyp_14672 : (k : ℝ) = 2 * ((genus Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, h_le_hyp_14672] at h_eq_hyp_7536
  nlinarith [h_eq_hyp_7536]

end Arithmetic2.CoreArithmeticNs3662.Height
