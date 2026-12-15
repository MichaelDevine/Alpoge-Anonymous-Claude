import Proofs.ConvexMeasure.ConstantFamilyPrimeZmodLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
namespace CoreArithmeticMonoNs

theorem abs_le_lem_380 (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := abs_le_lem_380 a ha n
    nlinarith

theorem core_arithmetic_exists_lem_912 (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := abs_le_lem_380 _ (by linarith) c
  nlinarith

theorem core_arithmetic_le_lem_130 (b : ℕ) : 0 ≤ coreArithmeticDef_2894 b := by
  have h : 0 ≤ absDef_302 b (coeff_eq_lem_2 b) := by unfold absDef_302 coreArithmeticDef_2748 coreArithmeticDef_800; positivity
  unfold coreArithmeticDef_2894
  have := le_max_right (max (max (absDef_34 b (coeff_eq_lem_2 b)) (coreArithmeticDef_554 b (coeff_eq_lem_2 b))) (coreArithmeticDef_1108 b (coeff_eq_lem_2 b))) (absDef_302 b (coeff_eq_lem_2 b))
  linarith

theorem core_arithmetic_le_lem_3192 (b : ℕ) (hb : 1 ≤ b) : coreArithmeticDef_2894 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := core_arithmetic_exists_lem_912 b hb
  have hc0 : |coeff_eq_lem_2 b| = 65 * (b : ℝ) + 5 := by
    unfold coeff_eq_lem_2
    rw [abs_of_nonneg (by positivity)]
    ring
  have val_fld_2436 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right val_fld_2436 (by linarith)
  have linear_recurrence_eq_lem_96 : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have linear_recurrence_eq_lem_228 : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : absDef_302 b (coeff_eq_lem_2 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [absDef_302, coreArithmeticDef_2748, coreArithmeticDef_800, hc0]; nlinarith
  have h_step_hyp_44032 : coreArithmeticDef_1108 b (coeff_eq_lem_2 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [coreArithmeticDef_1108, absDef_302, absDef_356, coreArithmeticDef_2748, coreArithmeticDef_1834, coreArithmeticDef_800, hc0]; nlinarith
  have h_ne_zero_hyp_832 : absDef_34 b (coeff_eq_lem_2 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [absDef_34, coreArithmeticDef_1108, absDef_302, absDef_356, absDef_452, coreArithmeticDef_188, coreArithmeticDef_2748, coreArithmeticDef_1834, coreArithmeticDef_800, hc0]; nlinarith
  have h_ne_zero_hyp_538 : coreArithmeticDef_554 b (coeff_eq_lem_2 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [coreArithmeticDef_554, coreArithmeticDef_1108, absDef_302, absDef_356, absDef_452, coreArithmeticDef_188, coreArithmeticDef_2748, coreArithmeticDef_1834, coreArithmeticDef_800, hc0]; nlinarith
  have hmax := max_le (max_le (max_le h_ne_zero_hyp_832 h_ne_zero_hyp_538) h_step_hyp_44032) hT
  unfold coreArithmeticDef_2894
  nlinarith

theorem core_arithmetic_le_lem_5484 (b k : ℕ) (hk : 1 ≤ k) : 0 < coreArithmeticDef_2348 b k ∧ coreArithmeticDef_2348 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * coreArithmeticDef_2348 b k ≤ 1 ∧ coreArithmeticDef_2894 b * k * coreArithmeticDef_2348 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := core_arithmetic_le_lem_130 b
  have h_eq_hyp_9468 : 0 ≤ coreArithmeticDef_2894 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < coreArithmeticDef_2894 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (coreArithmeticDef_2894 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < coreArithmeticDef_2348 b k := by unfold coreArithmeticDef_2348; exact lt_min one_pos (lt_min h1 h2)
  have e1 : coreArithmeticDef_2348 b k ≤ 1 := by unfold coreArithmeticDef_2348; exact min_le_left _ _
  have e2 : coreArithmeticDef_2348 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold coreArithmeticDef_2348; exact (min_le_right _ _).trans (min_le_left _ _)
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_2348 b k ≤ (1 / (k : ℝ)) / (coreArithmeticDef_2894 b * k + 1) := by
    unfold coreArithmeticDef_2348; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 h_eq_hyp_9468
    have h4 : coreArithmeticDef_2894 b * k * ((1 / (k : ℝ)) / (coreArithmeticDef_2894 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def coreArithmeticDef_782 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def coreArithmeticDef_1432 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * coreArithmeticDef_782 b k + 2 * b)
def coreArithmeticDef_78 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * coreArithmeticDef_782 b k ^ (b + 2)) ^ (8 * n ^ 2)
def coreArithmeticDef_1844 (b n k : ℕ) : ℕ := 7 * n * coreArithmeticDef_78 b n k * b * coreArithmeticDef_782 b k ^ 3 * coreArithmeticDef_1432 b n k ^ 2

theorem core_arithmetic_eq_lem_20050 (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * coreArithmeticDef_782 b k ^ 3 * coreArithmeticDef_1432 b n k * coreArithmeticDef_1844 b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (h_ne_zero_hyp_1932 : b ≤ b') (hnn : n ≤ n') (h_le_hyp_916 : k ≤ k')
include hb hk in
theorem core_arithmetic_le_lem_3662 : 0 < coreArithmeticDef_782 b k := by
  unfold coreArithmeticDef_782
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb h_ne_zero_hyp_1932 h_le_hyp_916 in
theorem core_arithmetic_le_lem_3570 : coreArithmeticDef_782 b k ≤ coreArithmeticDef_782 b' k' := by
  unfold coreArithmeticDef_782
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) h_ne_zero_hyp_1932
  gcongr
include hb hk h_ne_zero_hyp_1932 hnn h_le_hyp_916 in
theorem core_arithmetic_le_lem_998 : coreArithmeticDef_1432 b n k ≤ coreArithmeticDef_1432 b' n' k' := by
  unfold coreArithmeticDef_1432
  have := core_arithmetic_le_lem_3570 hb h_ne_zero_hyp_1932 h_le_hyp_916
  gcongr
include hb hn hk in
theorem core_arithmetic_lt_lem_568 : 0 < coreArithmeticDef_1432 b n k := by
  unfold coreArithmeticDef_1432
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem core_arithmetic_le_lem_3040 : 0 < coreArithmeticDef_78 b n k := by
  unfold coreArithmeticDef_78
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (core_arithmetic_le_lem_3662 hb hk) _)) _
include hb hk h_ne_zero_hyp_1932 hnn h_le_hyp_916 in
theorem core_arithmetic_le_lem_1278 : coreArithmeticDef_78 b n k ≤ coreArithmeticDef_78 b' n' k' := by
  unfold coreArithmeticDef_78
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : coreArithmeticDef_782 b k ^ (b + 2) ≤ coreArithmeticDef_782 b' k' ^ (b' + 2) := pm (core_arithmetic_le_lem_3662 hb hk) (core_arithmetic_le_lem_3570 hb h_ne_zero_hyp_1932 h_le_hyp_916) (by omega)
  have h3 : 3 ^ (25 + b) * coreArithmeticDef_782 b k ^ (b + 2) ≤ 3 ^ (25 + b') * coreArithmeticDef_782 b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (core_arithmetic_le_lem_3662 hb hk) _)) h3 h4
include hb hn hk in
theorem core_arithmetic_le_lem_176 : 0 < coreArithmeticDef_1844 b n k := by
  unfold coreArithmeticDef_1844
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (core_arithmetic_le_lem_3040 hb hk)) (by omega)) (pow_pos (core_arithmetic_le_lem_3662 hb hk) _)) (pow_pos (core_arithmetic_lt_lem_568 hb hn hk) _)
include hb hn hk h_ne_zero_hyp_1932 hnn h_le_hyp_916 in
theorem core_arithmetic_le_lem_5360 : coreArithmeticDef_1844 b n k ≤ coreArithmeticDef_1844 b' n' k' := by
  unfold coreArithmeticDef_1844
  have h1 := core_arithmetic_le_lem_1278 (n := n) (n' := n') hb hk h_ne_zero_hyp_1932 hnn h_le_hyp_916
  have h2 := core_arithmetic_le_lem_3570 hb h_ne_zero_hyp_1932 h_le_hyp_916
  have h3 := core_arithmetic_le_lem_998 hb hk h_ne_zero_hyp_1932 hnn h_le_hyp_916
  gcongr
include hb hn hk h_ne_zero_hyp_1932 hnn h_le_hyp_916 in
theorem core_arithmetic_le_lem_3612 : comparisonConstant b n k ≤ comparisonConstant b' n' k' := by
  rw [core_arithmetic_eq_lem_20050, core_arithmetic_eq_lem_20050]
  have h2 := core_arithmetic_le_lem_3570 hb h_ne_zero_hyp_1932 h_le_hyp_916
  have h3 := core_arithmetic_le_lem_998 hb hk h_ne_zero_hyp_1932 hnn h_le_hyp_916
  have h4 : coreArithmeticDef_1844 b n k ^ (2 * b) ≤ coreArithmeticDef_1844 b' n' k' ^ (2 * b') :=
    pm (core_arithmetic_le_lem_176 hb hn hk) (core_arithmetic_le_lem_5360 hb hn hk h_ne_zero_hyp_1932 hnn h_le_hyp_916) (by omega)
  gcongr
end mono

theorem computable_abs_lt_lem (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant b n k = 100 := by
  rw [core_arithmetic_eq_lem_20050]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, coreArithmeticDef_782]

theorem mvpoly_poly_deriv_exists_lem_52 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem matrix_det_eq_zero_lem_2 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_eq_lem {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_eq_lem_58 (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end CoreArithmeticMonoNs

open CoreArithmeticMonoNs in
theorem core_arithmetic_eq_lem_24524 : IsConvexMeasureLePred14 :=
  ⟨fun b hb => ⟨core_arithmetic_le_lem_130 b, core_arithmetic_le_lem_3192 b hb⟩, fun b k hk => core_arithmetic_le_lem_5484 b k hk⟩

open CoreArithmeticMonoNs in
theorem core_arithmetic_eq_zero_lem_218 : IsConvexMeasureLePred56 := by
  intro b b' n n' k k' h_ne_zero_hyp_1932 hnn h_le_hyp_916
  by_cases h : b * n * k = 0
  · rw [computable_abs_lt_lem b n k h, core_arithmetic_eq_lem_20050]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact core_arithmetic_le_lem_3612 hb hn hk h_ne_zero_hyp_1932 hnn h_le_hyp_916

open CoreArithmeticMonoNs in
theorem computable_eq_lem_1272 : IsComputableEqPred70 := by
  have coreArithmeticDef_2274 : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := computable_eq_lem coreArithmeticDef_2274 (computable_eq_lem_58 2)
  have hE : Computable fun k : ℕ => coreArithmeticDef_782 (k ^ 2) k := by
    have h := matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 1))) coreArithmeticDef_2274)
      (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 (10 ^ 4)) (computable_eq_lem hb (computable_eq_lem_58 2))) (computable_eq_lem (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hb) hb)) coreArithmeticDef_2274) (computable_eq_lem_58 1))
    exact h
  have hA : Computable fun k : ℕ => coreArithmeticDef_1432 (k ^ 2) k k := by
    have h := matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 4) coreArithmeticDef_2274) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 5) (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 2)) hE)) (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hb))
    exact h
  have hH : Computable fun k : ℕ => coreArithmeticDef_78 (k ^ 2) k k := by
    have h := computable_eq_lem (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 3) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 25) hb)) (computable_eq_lem hE (mvpoly_poly_deriv_exists_lem_52 hb (computable_eq_lem_58 2))))
      (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (computable_eq_lem coreArithmeticDef_2274 (computable_eq_lem_58 2)))
    exact h
  have hY : Computable fun k : ℕ => coreArithmeticDef_1844 (k ^ 2) k k := by
    have h := matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 7) coreArithmeticDef_2274) hH) hb) (computable_eq_lem hE (computable_eq_lem_58 3))) (computable_eq_lem hA (computable_eq_lem_58 2))
    exact h
  have h := mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) hb) coreArithmeticDef_2274) (computable_eq_lem hE (computable_eq_lem_58 3))) hA)
    (computable_eq_lem_58 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * coreArithmeticDef_782 (k ^ 2) k ^ 3 * coreArithmeticDef_1432 (k ^ 2) k k * coreArithmeticDef_1844 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 100) hb) coreArithmeticDef_2274) (computable_eq_lem hE (computable_eq_lem_58 3))) hA)
      (computable_eq_lem hY (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) hb))) (computable_eq_lem_58 100)
    exact h2
  have heq : comparisonConstantDiagonal = fun k : ℕ =>
      100 * k ^ 2 * k * coreArithmeticDef_782 (k ^ 2) k ^ 3 * coreArithmeticDef_1432 (k ^ 2) k k * coreArithmeticDef_1844 (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact core_arithmetic_eq_lem_20050 (k ^ 2) k k
  unfold IsComputableEqPred70
  rw [heq]
  exact h'

end Arithmetic2.E.ConstantFamily
