module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves

def IsLogHeightLePred2 {K : Type*} [Field K] (a b x : K) : Fin 7 → K :=
  ![x ^ 6, x ^ 4 * a, x ^ 2 * a ^ 2, a ^ 3, x ^ 3 * b, x * a * b, b ^ 2]

private lemma log_height_le_lem_144 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (v : ι → K) (i j : ι) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![v i, v j] = v ∘ ![i, j] := by
    ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

lemma log_height_le_lem_90 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {v : ι → K} (i : ι) {j : ι} (hj : v j ≠ 0) : logHeight₁ (v i) ≤ logHeight v + logHeight₁ (v j) := by
  have core_arithmetic_eq_lem_15176 : v ≠ 0 := fun h => hj (by simp [h])
  have h2 : (![v j, 1] : Fin 2 → K) ≠ 0 := by
    intro h; simpa using congrFun h 1
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ hj,
    ← logHeight_fun_mul_eq core_arithmetic_eq_lem_15176 h2]
  have h : v j • ![v i, 1] = (fun p : ι × Fin 2 => v p.1 * ![v j, 1] p.2) ∘ ![(i, 0), (j, 1)] := by
    ext k; fin_cases k <;> simp [mul_comm]
  rw [h]
  exact logHeight_comp_le _ _

lemma log_height_le_lem_134 {K : Type*} [Field K] [AdmissibleAbsValues K] {a b x : K}
    (hw : ![x ^ 6, a ^ 3, b ^ 2] ≠ 0) :
    logHeight (IsLogHeightLePred2 a b x) ≤ logHeight ![x ^ 6, a ^ 3, b ^ 2] := by
  let f : Fin 7 → Fin 6 → Fin 3 := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 2, 2], ![0, 1, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]
  let S : (Fin 6 → Fin 3) → K := fun I => ∏ k, (fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) k (I k)
  have deriv_coeff_nat_deg_le_lem_6 : IsLogHeightLePred2 a b x ^ 6 = S ∘ f := by
    ext i; fin_cases i <;> simp [S, f, IsLogHeightLePred2, Fin.prod_univ_succ] <;> ring
  have core_arithmetic_eq_lem_23628 := logHeight_pow (IsLogHeightLePred2 a b x) 6
  rw [deriv_coeff_nat_deg_le_lem_6] at core_arithmetic_eq_lem_23628
  have mvpoly_poly_tot_deg_le_lem_206 : logHeight S = ∑ _k : Fin 6, logHeight ![x ^ 6, a ^ 3, b ^ 2] :=
    logHeight_fun_prod_eq (x := fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) fun _ => hw
  have hle := logHeight_comp_le f S
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mvpoly_poly_tot_deg_le_lem_206
  push_cast at core_arithmetic_eq_lem_23628 mvpoly_poly_tot_deg_le_lem_206
  linarith

private lemma log_height_finrank_log_le_lem_44 {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) :
    logHeight₁ (y ^ 4 / IsLogHeightLePred2 a b x j) ≤
      finrank ℚ F * Real.log 9 + 9 * logHeight (IsLogHeightLePred2 a b x) := by
  have hsum : y ^ 4 = ∑ k : Fin 9, IsLogHeightLePred2 a b x (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, IsLogHeightLePred2]
    ring
  rw [hsum, Finset.sum_div]
  refine (logHeight₁_sum_le _ _).trans ?_
  have h_step_hyp_57022 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    log_height_le_lem_144 (IsLogHeightLePred2 a b x) (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h_step_hyp_57022, Finset.card_univ, Fintype.card_fin]
  push_cast at h ⊢
  linarith

theorem AbelianHeightsStruct106 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
    y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ht x + ht y ≤ C * (1 + ht a + ht b + logHeightFinrankDef_6 a b x) ∧
        ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + logHeightFinrankDef_6 a b x) := by
  refine ⟨300, by norm_num, fun F _ _ a b x y hy hΔ => ?_⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_step_hyp_57022 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      rintro rfl
      exact hΔ (by simp [ha])
    · exact Or.inl ha
  have hw : (![x ^ 6, a ^ 3, b ^ 2] : Fin 3 → F) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp at h1 h2
    rcases hab with h | h <;> contradiction
  set H := logHeight ![x ^ 6, a ^ 3, b ^ 2] with hH
  set d : ℝ := (finrank ℚ F : ℝ) with h_abs_hyp_130
  have hL := log_height_le_lem_134 hw
  have h_ne_zero_hyp_280 : 0 ≤ H := logHeight_nonneg _
  have ha0 := zero_le_logHeight₁ a
  have polynomial_rings_eq_lem_496 := zero_le_logHeight₁ b
  have hx0 := zero_le_logHeight₁ x
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_log_le_hyp_360 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
  have h_le_hyp_4202 : 6 * logHeight₁ x ≤ H + 3 * logHeight₁ a + 2 * logHeight₁ b := by
    have core_arithmetic_eq_lem_23628 : logHeight₁ (x ^ 6) = 6 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (a ^ 3) = 3 * logHeight₁ a := by rw [logHeight₁_pow]; norm_num
    have h2 : logHeight₁ (b ^ 2) = 2 * logHeight₁ b := by rw [logHeight₁_pow]; norm_num
    rcases hab with ha | hb
    · have := log_height_le_lem_90 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 1) (by simpa using ha)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := log_height_le_lem_90 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 2) (by simpa using hb)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      linarith
  have hy2 : 2 * logHeight₁ y ≤ 2 * d * Real.log 2 + 4 * logHeight₁ x + logHeight₁ a + logHeight₁ b := by
    have h2 : logHeight₁ (y ^ 2) = 2 * logHeight₁ y := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have e1 := logHeight₁_add_le (x ^ 3 + a * x) b
    have e2 := logHeight₁_add_le (x ^ 3) (a * x)
    have matrix_linear_eq_lem_9940 := logHeight₁_mul_le a x
    rw [← hy, h2, h_step_hyp_57022] at e1
    rw [h_step_hyp_57022, h3] at e2
    linarith
  have h_lt_hyp_562 : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + 9 * H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / IsLogHeightLePred2 a b x 1)⁻¹ := by
      simp only [IsLogHeightLePred2]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := log_height_finrank_log_le_lem_44 hy 1
    linarith
  have h_ne_zero_hyp_1914 : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + 9 * H) := by
    have e : ((x / y) ^ 6 * b) ^ 2 = ((y ^ 4 / IsLogHeightLePred2 a b x 0) * (y ^ 4 / IsLogHeightLePred2 a b x 0) *
        (y ^ 4 / IsLogHeightLePred2 a b x 6))⁻¹ := by
      simp only [IsLogHeightLePred2]
      simp
      field_simp
    have h2 : logHeight₁ (((x / y) ^ 6 * b) ^ 2) = 2 * logHeight₁ ((x / y) ^ 6 * b) := by
      rw [logHeight₁_pow]; norm_num
    rw [← h2, e, logHeight₁_inv]
    have m1 := logHeight₁_mul_le ((y ^ 4 / IsLogHeightLePred2 a b x 0) * (y ^ 4 / IsLogHeightLePred2 a b x 0))
      (y ^ 4 / IsLogHeightLePred2 a b x 6)
    have log_sum_prod_exists_lem := logHeight₁_mul_le (y ^ 4 / IsLogHeightLePred2 a b x 0) (y ^ 4 / IsLogHeightLePred2 a b x 0)
    have linear_recurrence_eq_lem_476 := log_height_finrank_log_le_lem_44 hy 0
    have core_arithmetic_le_of_matrix_zmod_lem := log_height_finrank_log_le_lem_44 hy 6
    linarith
  have hy0 := zero_le_logHeight₁ y
  have hW : logHeightFinrankDef_6 a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (300 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      300 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    nlinarith
  · rw [← add_div, show (300 : ℝ) * (1 + H / (12 * d)) = 300 * (d + H / 12) / d by field_simp]
    gcongr
    nlinarith

end Corollaries.Integral
