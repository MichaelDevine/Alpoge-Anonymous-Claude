import Proofs.WittSubspace.DMvpolyPolyDiscr

namespace Arithmetic2.D

theorem core_arithmetic_le_lem_5578 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    Q ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d) * (c1 a N d + 1) ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) ∧
    2 * (2 * polynomial_rings_ne_zero_lem_12 a N + 1) * c1 a N d ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) := by
  unfold wittSubspaceDef_410
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d) * (c1 a N d + 1) ≤ (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (matrix_linear_eq_lem_12938 a N d + combinatoricsGraphDef_290 a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * polynomial_rings_ne_zero_lem_12 a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * polynomial_rings_ne_zero_lem_12 a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * polynomial_rings_ne_zero_lem_12 a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem core_arithmetic_le_lem_3742 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * polynomialRingsDef_92 a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * polynomialRingsDef_92 a N d := by
  unfold polynomialRingsDef_92 polynomialRingsDef_192
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_le_hyp_6090 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (polynomial_rings_ne_zero_lem_12 a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem core_arithmetic_eq_lem_13944 (c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 : ℕ → ℕ → ℕ → ℕ) : IsWittSubspaceLePred172 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_eq_hyp_6070 hlo mvpoly_poly_ideal_exists_lem_42 h_step_hyp_4140
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := core_arithmetic_le_lem_5578 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d J₀ Q
  obtain ⟨s1, s2⟩ := core_arithmetic_le_lem_3742 ha hN hd
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ wittSubspaceDef_410 c1 matrix_linear_eq_lem_12938 combinatoricsGraphDef_290 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_step_hyp_61424) h_eq_hyp_6070
  have e1 := below _ linear_recurrence_eq_lem_486
  have e2 := below _ linear_recurrence_eq_lem_500
  have matrix_linear_eq_lem_9940 := below _ linear_recurrence_eq_lem_320
  have matrix_linear_eq_lem_662 := below _ linear_recurrence_eq_lem_844
  have matrix_linear_eq_lem_8308 := below _ linear_recurrence_eq_lem_372
  have core_arithmetic_eq_lem_18972 := below _ core_arithmetic_le_of_matrix_zmod_lem
  push_cast at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972
  have matrix_linear_mem_lem_2736 : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have h_finrank_le_hyp_74 : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have h_lt_hyp_660 : 0 < polynomialRingsDef_92 a N d := by unfold polynomialRingsDef_92 polynomialRingsDef_192; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (polynomialRingsDef_92 a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (polynomialRingsDef_92 a N d : ℝ) := by
    exact_mod_cast s2
  have h_le_hyp_13392 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast matrix_linear_mem_lem_2736
  have h_le_hyp_7278 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast h_finrank_le_hyp_74
  have mvpoly_poly_tot_deg_exists_lem_18 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have matrix_linear_exists_lem_470 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < (polynomialRingsDef_92 a N d : ℝ) := by exact_mod_cast h_lt_hyp_660
  have hn1 : ((polynomial_rings_ne_zero_lem_12 a N + 1 : ℕ) : ℝ) = (polynomial_rings_ne_zero_lem_12 a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (polynomialRingsDef_92 a N d : ℝ)
  set n : ℝ := (polynomial_rings_ne_zero_lem_12 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
  have h_le_hyp_326 : 0 ≤ c * X := mul_nonneg hc0 h_step_hyp_61424
  have h_subset_hyp_160 : c * X + X < h := by linarith
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_7130 : 10 ≤ m := by linarith
  have matrix_eq_zero_lem_168 : 0 < m * h := mul_pos (by linarith) infPlaceFinPlaceDiscrDef
  have h_le_hyp_5840 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right h_le_hyp_7130 infPlaceFinPlaceDiscrDef.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨matrix_eq_zero_lem_168, ?_, ?_, ?_, div_nonneg (by linarith) matrix_eq_zero_lem_168.le, div_mul_cancel₀ _ matrix_eq_zero_lem_168.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ matrix_eq_zero_lem_168]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ matrix_eq_zero_lem_168]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right h_le_hyp_13392 infPlaceFinPlaceDiscrDef.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right h_le_hyp_7278 infPlaceFinPlaceDiscrDef.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_18972.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have core_arithmetic_eq_of_matrix_lem_356 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 matrix_eq_zero_lem_168]
      have := mul_le_mul_of_nonneg_right key core_arithmetic_exists_lem_758.le
      have := mul_le_mul_of_nonneg_right r1 infPlaceFinPlaceDiscrDef.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((matrix_linear_eq_lem_12938 a N d : ℝ) + combinatoricsGraphDef_290 a N d) * (1 + c * X) ≤ ((matrix_linear_eq_lem_12938 a N d : ℝ) + combinatoricsGraphDef_290 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right r2 infPlaceFinPlaceDiscrDef.le
    linarith

end Arithmetic2.D
