module
public import Proofs.ArtinGalois.CurvesSumStruct178

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

section Heights
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_le_lem_284 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma finrank_log_le_lem_28 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have absDef_436 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [absDef_436] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma log_height_le_lem_140 (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

private lemma abs_le_lem_74 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht]
  | succ k ih =>
    push_cast
    have h1 := finrank_log_le_lem_28 (k : F) 1
    have h2 : ht (1 : F) = 0 := by simp [ht]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith

end Heights

private lemma abelian_heights_le_lem_636 {m n : ℕ} (hm : m ≤ n) : (m + 1) * (2 * n) ≤ (n + 2) ^ 12 := by
  have a : (m + 1) * (2 * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have b : (n + 2) * ((n + 2) * (n + 2)) = (n + 2) ^ 3 := by ring
  have c : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma abelian_heights_le_lem_392 {m n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ n) :
    ((m : ℝ) + 1 + 2 * n + 2) ^ 4 * (1 + H) + ((m : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (n : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have h0 : 0 ≤ (m : ℝ) + 1 + 2 * n + 2 := by positivity
  have h1 : (m : ℝ) + 1 + 2 * n + 2 ≤ x ^ 2 := by nlinarith
  have h2 : ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ x ^ 8 := by
    calc ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = x ^ 8 := by ring
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 4
    norm_num at this
    exact this
  have h_le_hyp_6580 : x ≤ x ^ 8 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_dvd_hyp_98 : 0 ≤ x ^ 8 := by positivity
  have h3 : x ^ 8 + x ≤ x ^ 12 := by
    have : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left h_norm_lt_hyp_22 h_dvd_hyp_98
    have e : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    linarith
  have h_le_hyp_1782 : 0 ≤ 1 + H := by linarith
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right h2 h_le_hyp_1782
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_right h3 h_le_hyp_1782
  have linear_recurrence_eq_lem_320 : 0 ≤ x * H := by positivity
  nlinarith

theorem abelian_heights_eq_lem_1772 : IsArtinGaloisEqPred2198 := by
  intro h_step_hyp_4524 h_step_hyp_27950 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨coeff_ne_zero_of_val_lem, h_sum_hyp_218⟩ := h_step_hyp_4524 F K 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l l' => 𝓑.table l l' 0 with h_step_hyp_60652
  have IsPolyCoeffNatDegLePred6 : ∀ i j, (T i j).natDegree ≤ 2 * n := by
    intro i j
    by_cases h0 : 𝓑.table i j 0 = 0
    · simp [T, h0]
    · have h := 𝓑.nat_deg_ne_zero_fld i j 0 h0
      rw [𝓑.d_zero] at h
      have hi := hd i
      have hj := hd j
      simp only [T, Matrix.of_apply]
      omega
  have h_eq_hyp_7622 : ∀ i j k, ht ((T i j).coeff k) ≤ H := fun i j k => hT i j 0 k
  obtain ⟨h_step_hyp_22248, h_step_hyp_36422, hadj⟩ := h_step_hyp_27950 F (𝓑.m + 1) (2 * n) T H hH IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
  have hD : (𝓑.m + 1) * (2 * n) ≤ artinGaloisDef_424 n := abelian_heights_le_lem_636 hm
  have hB := abelian_heights_le_lem_392 (H := H) hH hm
  have hm0 : (0 : ℝ) ≤ (𝓑.m : ℝ) + 1 := by positivity
  have hs : ht ((𝓑.m + 1 : F)⁻¹) ≤ (𝓑.m : ℝ) + 1 := by
    rw [log_height_le_lem_140]
    have h := abs_le_lem_74 (F := F) (𝓑.m + 1)
    push_cast at h
    exact h
  refine ⟨T.det, fun l b => C ((𝓑.m + 1 : F)⁻¹) * T.adjugate b l, coeff_ne_zero_of_val_lem, h_step_hyp_22248.trans hD,
    fun j => ?_, fun l b => ⟨(natDegree_C_mul_le _ _).trans ((hadj b l).1.trans hD), fun j => ?_⟩,
    fun l => h_sum_hyp_218 l⟩
  · have h := h_step_hyp_36422 j
    unfold artinGaloisDef_424
    push_cast at h ⊢
    linarith
  · rw [coeff_C_mul]
    have h1 := finrank_le_lem_284 ((𝓑.m + 1 : F)⁻¹) ((T.adjugate b l).coeff j)
    have h2 := (hadj b l).2 j
    unfold artinGaloisDef_424
    push_cast at h2 ⊢
    linarith

end Corollaries.Curves
