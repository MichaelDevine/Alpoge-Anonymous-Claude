module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

def auxDef_7302 {K : Type*} [Field K] (a b x : K) : Fin 7 → K :=
  ![x ^ 6, x ^ 4 * a, x ^ 2 * a ^ 2, a ^ 3, x ^ 3 * b, x * a * b, b ^ 2]

private lemma aux_le_lem_9068 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    (v : ι → K) (i j : ι) : logHeight₁ (v i / v j) ≤ logHeight v := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![v i, v j] = v ∘ ![i, j] := by
    ext k; fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

lemma aux_le_lem_6128 {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
    {v : ι → K} (i : ι) {j : ι} (hj : v j ≠ 0) : logHeight₁ (v i) ≤ logHeight v + logHeight₁ (v j) := by
  have aux_sym_6589 : v ≠ 0 := fun h => hj (by simp [h])
  have h2 : (![v j, 1] : Fin 2 → K) ≠ 0 := by
    intro h; simpa using congrFun h 1
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← logHeight_smul_eq_logHeight _ hj,
    ← logHeight_fun_mul_eq aux_sym_6589 h2]
  have h : v j • ![v i, 1] = (fun p : ι × Fin 2 => v p.1 * ![v j, 1] p.2) ∘ ![(i, 0), (j, 1)] := by
    ext k; fin_cases k <;> simp [mul_comm]
  rw [h]
  exact logHeight_comp_le _ _

lemma aux_le_lem_8149 {K : Type*} [Field K] [AdmissibleAbsValues K] {a b x : K}
    (hw : ![x ^ 6, a ^ 3, b ^ 2] ≠ 0) :
    logHeight (auxDef_7302 a b x) ≤ logHeight ![x ^ 6, a ^ 3, b ^ 2] := by
  let f : Fin 7 → Fin 6 → Fin 3 := ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1], ![0, 0, 0, 2, 2, 2], ![0, 1, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2]]
  let S : (Fin 6 → Fin 3) → K := fun I => ∏ k, (fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) k (I k)
  have aux_sym_5406 : auxDef_7302 a b x ^ 6 = S ∘ f := by
    ext i; fin_cases i <;> simp [S, f, auxDef_7302, Fin.prod_univ_succ] <;> ring
  have aux_sym_10106 := logHeight_pow (auxDef_7302 a b x) 6
  rw [aux_sym_5406] at aux_sym_10106
  have aux_sym_8200 : logHeight S = ∑ _k : Fin 6, logHeight ![x ^ 6, a ^ 3, b ^ 2] :=
    logHeight_fun_prod_eq (x := fun _ : Fin 6 => ![x ^ 6, a ^ 3, b ^ 2]) fun _ => hw
  have hle := logHeight_comp_le f S
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_8200
  push_cast at aux_sym_10106 aux_sym_8200
  linarith

private lemma finrank_log_le_of_number_field_lem_44 {F : Type} [Field F] [NumberField F] {a b x y : F}
    (hy : y ^ 2 = x ^ 3 + a * x + b) (j : Fin 7) :
    logHeight₁ (y ^ 4 / auxDef_7302 a b x j) ≤
      finrank ℚ F * Real.log 9 + 9 * logHeight (auxDef_7302 a b x) := by
  have hsum : y ^ 4 = ∑ k : Fin 9, auxDef_7302 a b x (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy]
    simp [Fin.sum_univ_succ, auxDef_7302]
    ring
  rw [hsum, Finset.sum_div]
  refine (logHeight₁_sum_le _ _).trans ?_
  have h_step_50472 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have h := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    aux_le_lem_9068 (auxDef_7302 a b x) (![0, 1, 1, 2, 4, 4, 5, 5, 6] k) j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h_step_50472, Finset.card_univ, Fintype.card_fin]
  push_cast at h ⊢
  linarith

theorem number_field_ne_zero_lem : ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] (a b x y : F),
    y ^ 2 = x ^ 3 + a * x + b → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ht x + ht y ≤ C * (1 + ht a + ht b + auxDef_8140 a b x) ∧
        ht ((x / y) ^ 4 * a) + ht ((x / y) ^ 6 * b) ≤ C * (1 + auxDef_8140 a b x) := by
  refine ⟨300, by norm_num, fun F _ _ a b x y hy hΔ => ?_⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_step_50472 : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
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
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  have hL := aux_le_lem_8149 hw
  have h_step_8519 : 0 ≤ H := logHeight_nonneg _
  have ha0 := zero_le_logHeight₁ a
  have aux_sym_989 := zero_le_logHeight₁ b
  have hx0 := zero_le_logHeight₁ x
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_step_17969 : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 by norm_num)
    linarith
  have h_step_15339 : 6 * logHeight₁ x ≤ H + 3 * logHeight₁ a + 2 * logHeight₁ b := by
    have aux_sym_10106 : logHeight₁ (x ^ 6) = 6 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (a ^ 3) = 3 * logHeight₁ a := by rw [logHeight₁_pow]; norm_num
    have h2 : logHeight₁ (b ^ 2) = 2 * logHeight₁ b := by rw [logHeight₁_pow]; norm_num
    rcases hab with ha | hb
    · have := aux_le_lem_6128 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 1) (by simpa using ha)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      linarith
    · have := aux_le_lem_6128 (v := ![x ^ 6, a ^ 3, b ^ 2]) 0 (j := 2) (by simpa using hb)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      linarith
  have hy2 : 2 * logHeight₁ y ≤ 2 * d * Real.log 2 + 4 * logHeight₁ x + logHeight₁ a + logHeight₁ b := by
    have h2 : logHeight₁ (y ^ 2) = 2 * logHeight₁ y := by rw [logHeight₁_pow]; norm_num
    have h3 : logHeight₁ (x ^ 3) = 3 * logHeight₁ x := by rw [logHeight₁_pow]; norm_num
    have e1 := logHeight₁_add_le (x ^ 3 + a * x) b
    have e2 := logHeight₁_add_le (x ^ 3) (a * x)
    have aux_sym_7858 := logHeight₁_mul_le a x
    rw [← hy, h2, h_step_50472] at e1
    rw [h_step_50472, h3] at e2
    linarith
  have h_step_14865 : logHeight₁ ((x / y) ^ 4 * a) ≤ d * Real.log 9 + 9 * H := by
    have e : (x / y) ^ 4 * a = (y ^ 4 / auxDef_7302 a b x 1)⁻¹ := by
      simp only [auxDef_7302]
      simp
      field_simp
    rw [e, logHeight₁_inv]
    have := finrank_log_le_of_number_field_lem_44 hy 1
    linarith
  have h_step_51393 : 2 * logHeight₁ ((x / y) ^ 6 * b) ≤ 3 * (d * Real.log 9 + 9 * H) := by
    have e : ((x / y) ^ 6 * b) ^ 2 = ((y ^ 4 / auxDef_7302 a b x 0) * (y ^ 4 / auxDef_7302 a b x 0) *
        (y ^ 4 / auxDef_7302 a b x 6))⁻¹ := by
      simp only [auxDef_7302]
      simp
      field_simp
    have h2 : logHeight₁ (((x / y) ^ 6 * b) ^ 2) = 2 * logHeight₁ ((x / y) ^ 6 * b) := by
      rw [logHeight₁_pow]; norm_num
    rw [← h2, e, logHeight₁_inv]
    have m1 := logHeight₁_mul_le ((y ^ 4 / auxDef_7302 a b x 0) * (y ^ 4 / auxDef_7302 a b x 0))
      (y ^ 4 / auxDef_7302 a b x 6)
    have aux_sym_1112 := logHeight₁_mul_le (y ^ 4 / auxDef_7302 a b x 0) (y ^ 4 / auxDef_7302 a b x 0)
    have aux_sym_5270 := finrank_log_le_of_number_field_lem_44 hy 0
    have aux_sym_7150 := finrank_log_le_of_number_field_lem_44 hy 6
    linarith
  have hy0 := zero_le_logHeight₁ y
  have hW : auxDef_8140 a b x = H / (12 * d) := rfl
  simp only [ht, hW]
  constructor
  · rw [← add_div, show (300 : ℝ) * (1 + logHeight₁ a / d + logHeight₁ b / d + H / (12 * d)) =
      300 * (d + logHeight₁ a + logHeight₁ b + H / 12) / d by field_simp]
    gcongr
    nlinarith
  · rw [← add_div, show (300 : ℝ) * (1 + H / (12 * d)) = 300 * (d + H / 12) / d by field_simp]
    gcongr
    nlinarith

end AuxNs3019.Integral
