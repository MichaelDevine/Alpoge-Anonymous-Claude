module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly52

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section AuxNs1028
variable {F : Type} [Field F] [NumberField F]

private lemma aux_le_lem_8445 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hF.le

private lemma log_le_lem_372 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have aux_sym_8248 : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [aux_sym_8248] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma aux_eq_lem_13536 (x : F) : ht x⁻¹ = ht x := by
  unfold ht
  rw [Height.logHeight₁_inv]

private lemma aux_le_lem_320 (n : ℕ) : ht (n : F) ≤ n := by
  induction n with
  | zero => simp [ht]
  | succ k ih =>
    push_cast
    have h1 := log_le_lem_372 (k : F) 1
    have h2 : ht (1 : F) = 0 := by simp [ht]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith

end AuxNs1028

private lemma aux_le_lem_5888 {m n : ℕ} (hm : m ≤ n) : (m + 1) * (2 * n) ≤ (n + 2) ^ 12 := by
  have a : (m + 1) * (2 * n) ≤ (n + 2) * ((n + 2) * (n + 2)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have b : (n + 2) * ((n + 2) * (n + 2)) = (n + 2) ^ 3 := by ring
  have c : (n + 2) ^ 3 ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma aux_le_lem_3055 {m n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm : m ≤ n) :
    ((m : ℝ) + 1 + 2 * n + 2) ^ 4 * (1 + H) + ((m : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set x : ℝ := (n : ℝ) + 2 with hx
  have hx2 : 2 ≤ x := by linarith
  have h0 : 0 ≤ (m : ℝ) + 1 + 2 * n + 2 := by positivity
  have h1 : (m : ℝ) + 1 + 2 * n + 2 ≤ x ^ 2 := by nlinarith
  have h2 : ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ x ^ 8 := by
    calc ((m : ℝ) + 1 + 2 * n + 2) ^ 4 ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = x ^ 8 := by ring
  have h_step_17156 : (16 : ℝ) ≤ x ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx2 4
    norm_num at this
    exact this
  have h_step_23563 : x ≤ x ^ 8 := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_21241 : 0 ≤ x ^ 8 := by positivity
  have h3 : x ^ 8 + x ≤ x ^ 12 := by
    have : x ^ 8 * 16 ≤ x ^ 8 * x ^ 4 := mul_le_mul_of_nonneg_left h_step_17156 h_step_21241
    have e : x ^ 8 * x ^ 4 = x ^ 12 := by ring
    linarith
  have h_step_6656 : 0 ≤ 1 + H := by linarith
  have aux_sym_5336 := mul_le_mul_of_nonneg_right h2 h_step_6656
  have aux_sym_5555 := mul_le_mul_of_nonneg_right h3 h_step_6656
  have aux_sym_3657 : 0 ≤ x * H := by positivity
  nlinarith

theorem aux_lem_18380 : auxDef_13813 := by
  intro h_step_3975 h_step_24698 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨aux_sym_8036, h_step_35907⟩ := h_step_3975 F K 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) F[X] :=
    Matrix.of fun l l' => 𝓑.table l l' 0 with h_step_53689
  have aux_sym_8921 : ∀ i j, (T i j).natDegree ≤ 2 * n := by
    intro i j
    by_cases h0 : 𝓑.table i j 0 = 0
    · simp [T, h0]
    · have h := 𝓑.poly_fld_10 i j 0 h0
      rw [𝓑.d_zero] at h
      have hi := hd i
      have hj := hd j
      simp only [T, Matrix.of_apply]
      omega
  have h_step_43670 : ∀ i j k, ht ((T i j).coeff k) ≤ H := fun i j k => hT i j 0 k
  obtain ⟨h_step_19673, h_step_32139, hadj⟩ := h_step_24698 F (𝓑.m + 1) (2 * n) T H hH aux_sym_8921 h_step_43670
  have hD : (𝓑.m + 1) * (2 * n) ≤ auxDef_3440 n := aux_le_lem_5888 hm
  have hB := aux_le_lem_3055 (H := H) hH hm
  have hm0 : (0 : ℝ) ≤ (𝓑.m : ℝ) + 1 := by positivity
  have hs : ht ((𝓑.m + 1 : F)⁻¹) ≤ (𝓑.m : ℝ) + 1 := by
    rw [aux_eq_lem_13536]
    have h := aux_le_lem_320 (F := F) (𝓑.m + 1)
    push_cast at h
    exact h
  refine ⟨T.det, fun l b => C ((𝓑.m + 1 : F)⁻¹) * T.adjugate b l, aux_sym_8036, h_step_19673.trans hD,
    fun j => ?_, fun l b => ⟨(natDegree_C_mul_le _ _).trans ((hadj b l).1.trans hD), fun j => ?_⟩,
    fun l => h_step_35907 l⟩
  · have h := h_step_32139 j
    unfold auxDef_3440
    push_cast at h ⊢
    linarith
  · rw [coeff_C_mul]
    have h1 := aux_le_lem_8445 ((𝓑.m + 1 : F)⁻¹) ((T.adjugate b l).coeff j)
    have h2 := (hadj b l).2 j
    unfold auxDef_3440
    push_cast at h2 ⊢
    linarith

end AuxNs3019.AuxNs6255
