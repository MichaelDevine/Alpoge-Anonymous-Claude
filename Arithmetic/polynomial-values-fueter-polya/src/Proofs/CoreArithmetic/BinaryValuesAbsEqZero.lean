module
public import Proofs.CombinatoricsGraph.BinaryValuesSum482

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues

namespace CoreArithmeticNs3232

def abs_eq_zero_lem_246 {ι : Type*} (k : ℕ) (a : ℝ) (matrix_linear_exists_lem_1118 mvpolyPolyDef_184 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ matrix_linear_exists_lem_1118, c i * t ^ d i + ∑ i ∈ mvpolyPolyDef_184, c i * s ^ p i * t ^ d i

theorem exp_le_lem_82 {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (h_step_hyp_60038 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (coeff_ne_zero_of_val_lem : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have h_step_hyp_15586 : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le h_step_hyp_60038 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem matrix_linear_prop_of_matrix_lem {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (matrix_linear_exists_lem_1118 mvpolyPolyDef_184 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ matrix_linear_exists_lem_1118, c i ≠ 0) (hinj : Set.InjOn d matrix_linear_exists_lem_1118)
    (hSR : ∀ i ∈ mvpolyPolyDef_184, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have h_lt_hyp_894 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨matrix_linear_exists_lem_1216, combinatoricsGraphDef_604, hA⟩ := abs_sum_le_lem_214 matrix_linear_exists_lem_1118 c d h_lt_hyp_894 hSA hinj
  obtain ⟨ArtinGaloisStruct496, h_le_hyp_3118⟩ : ∃ x : ℝ, x = ∑ i ∈ mvpolyPolyDef_184, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_39150, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ mvpolyPolyDef_184, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_35012, h_le_hyp_6564⟩ : ∃ x : ℝ, x = ∑ i ∈ mvpolyPolyDef_184, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_49924, h_step_hyp_35326⟩ : ∃ x : ℝ, x = 4 * k * |a| + max matrix_linear_exists_lem_1216 0 * (1 + 4 * |a| + ArtinGaloisStruct496) + h_step_hyp_35012 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have h_le_hyp_4022 : 0 < L := by rw [hL]; positivity
  have h_le_hyp_15426 : 0 ≤ ArtinGaloisStruct496 := by rw [h_le_hyp_3118]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_hyp_8522 : 0 ≤ h_step_hyp_39150 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_hyp_292 : 0 ≤ h_step_hyp_35012 := by rw [h_le_hyp_6564]; exact Finset.sum_nonneg fun i _ => by positivity
  have h_le_hyp_5026 : 0 ≤ max matrix_linear_exists_lem_1216 0 := le_max_right _ _
  have h_le_hyp_12404 : 0 ≤ h_step_hyp_49924 := by rw [h_step_hyp_35326]; positivity
  have polynomial_rings_eq_lem_1442 : 0 ≤ (h_step_hyp_39150 + 2 + h_step_hyp_49924) / L := by positivity
  refine ⟨2 + |combinatoricsGraphDef_604| + (h_step_hyp_39150 + 2 + h_step_hyp_49924) / L, by linarith [abs_nonneg combinatoricsGraphDef_604], ?_⟩
  intro B σ G s t hB h_ne_zero_hyp_1136 hσ hG hs _ht h_mem_hyp_2430
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |combinatoricsGraphDef_604| + (h_step_hyp_39150 + 2 + h_step_hyp_49924) / L := ⟨_, rfl⟩
  rw [← hC] at hB h_ne_zero_hyp_1136 ⊢
  have val_fld_4704 : h_step_hyp_39150 + 2 + h_step_hyp_49924 ≤ C * L := by
    have h1 : (h_step_hyp_39150 + 2 + h_step_hyp_49924) / L * L = h_step_hyp_39150 + 2 + h_step_hyp_49924 := div_mul_cancel₀ _ h_le_hyp_4022.ne'
    have h2 : 0 ≤ (2 + |combinatoricsGraphDef_604|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have val_fld_1540 : 2 ≤ C := by rw [hC]; linarith [abs_nonneg combinatoricsGraphDef_604]
  have h_step_hyp_23234 : combinatoricsGraphDef_604 ≤ C := by rw [hC]; linarith [le_abs_self combinatoricsGraphDef_604]
  obtain ⟨h_step_hyp_4472, h_step_hyp_55464, h_step_hyp_14660, h_step_hyp_13386, abs_sum_le_lem_246⟩ := h_mem_hyp_2430 0
  obtain ⟨h_step_hyp_54976, h_step_hyp_41098, h_lt_hyp_148, h_step_hyp_13552, hv1⟩ := h_mem_hyp_2430 1
  have hB0 : 0 < B := by linarith
  have h_le_hyp_11494 : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left h_step_hyp_14660 he.le) h_step_hyp_13386
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have val_fld_1154 : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have h_le_hyp_11368 : 1 ≤ Y := by linarith
  have h_step_hyp_60038 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(h_mem_hyp_2430 i).2.2.2.1]
  have h_le_hyp_9756 : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (h_mem_hyp_2430 i).2.2.1
  have h_le_hyp_14306 : C ≤ σ * Y := le_trans h_ne_zero_hyp_1136 (mul_le_mul_of_nonneg_left val_fld_1154 h_le_hyp_11494.le)
  have h_le_hyp_4622 : C ≤ Y := le_trans hB val_fld_1154
  have h_le_hyp_14024 : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_11494.le
    linarith
  have h_le_hyp_7192 : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left h_le_hyp_4622 h_le_hyp_11494.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := le_trans (abs_nonneg _) abs_sum_le_lem_246
  have h_step_hyp_59642 : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le val_fld_1154 k) (by positivity))
  have hw1 : ∀ i ∈ mvpolyPolyDef_184, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => exp_le_lem_82 h_le_hyp_11494 h_le_hyp_11368 h_step_hyp_60038 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have core_arithmetic_exists_lem_718 : ∀ i ∈ mvpolyPolyDef_184, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left h_le_hyp_14024 h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) h_mem_hyp_2608
  have mvpoly_poly_submodule_exists_lem_6 : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (h_mem_hyp_2430 i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨MatrixLinearNs816, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ mvpolyPolyDef_184, c i * sumDef_482 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨MatrixLinearNs900, h_le_hyp_8790⟩ : ∃ x : ℝ, x = ∑ i ∈ matrix_linear_exists_lem_1118, c i * sumDef_482 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsNs134, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ mvpolyPolyDef_184, c i * s 1 ^ p i * sumDef_482 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + MatrixLinearNs816 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * sumDef_482 (t 0) (t 1) k + MatrixLinearNs900 + PolynomialRingsNs134 := ⟨_, rfl⟩
  have coreArithmeticDef_2274 : abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 0) (t 0) - abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ matrix_linear_exists_lem_1118, c i * t 0 ^ d i - ∑ i ∈ matrix_linear_exists_lem_1118, c i * t 1 ^ d i = (t 0 - t 1) * MatrixLinearNs900 := by
      rw [← Finset.sum_sub_distrib, h_le_hyp_8790, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * abs_le_lem_1420 (t 0) (t 1) (d i)
    have coreArithmeticDef_1016 : ∑ i ∈ mvpolyPolyDef_184, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ mvpolyPolyDef_184, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * MatrixLinearNs816 + (t 0 - t 1) * PolynomialRingsNs134 := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * abs_le_lem_1420 (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * abs_le_lem_1420 (t 0) (t 1) (d i)
    have core_arithmetic_le_lem_5014 := abs_le_lem_1420 (t 0) (t 1) k
    simp only [abs_eq_zero_lem_246]
    rw [hP, hQ]
    linear_combination eA + coreArithmeticDef_1016 + (a * s 1 ^ 2) * core_arithmetic_le_lem_5014
  have h_abs_le_hyp_236 : 2 * σ * Y * |MatrixLinearNs816| ≤ h_step_hyp_39150 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |MatrixLinearNs816| ≤
        ∑ i ∈ mvpolyPolyDef_184, 2 * σ * Y * (|c i| * |sumDef_482 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := abs_le_lem_326 (h_mem_hyp_2430 0).2.1 (h_mem_hyp_2430 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |sumDef_482 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |sumDef_482 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have h_abs_le_hyp_126 : |MatrixLinearNs816| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have h_step_hyp_15586 : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |MatrixLinearNs816|) ≤ 2 * σ * Y * (h_step_hyp_39150 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |MatrixLinearNs816|) = C * (2 * σ * Y * |MatrixLinearNs816|) := by ring
        _ ≤ C * (h_step_hyp_39150 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (h_step_hyp_39150 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (h_step_hyp_39150 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (h_step_hyp_39150 * σ * Y ^ k) := by ring
    have h2 : C * |MatrixLinearNs816| ≤ h_step_hyp_39150 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : h_step_hyp_39150 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |MatrixLinearNs816| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have h_eq_hyp_1326 : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (h_le_hyp_9756 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-MatrixLinearNs816)
    rw [abs_neg, show P + -MatrixLinearNs816 = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ matrix_linear_exists_lem_1118, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + ArtinGaloisStruct496) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ mvpolyPolyDef_184, c i * s 1 ^ p i * t 1 ^ d i| ≤ ArtinGaloisStruct496 * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [h_le_hyp_3118, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (mvpoly_poly_submodule_exists_lem_6 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (core_arithmetic_exists_lem_718 i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mvpoly_poly_submodule_exists_lem_6 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ matrix_linear_exists_lem_1118, c i * t 1 ^ d i =
        abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ mvpolyPolyDef_184, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [abs_eq_zero_lem_246]; ring
    rw [e1]
    have h4 := hsub (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ mvpolyPolyDef_184, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ h_step_hyp_49924 * (σ ^ 2 * Y ^ k) := by
    have polynomial_rings_eq_lem_774 : Y * |a * s 1 ^ 2 * sumDef_482 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := abs_le_lem_326 (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |sumDef_482 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |sumDef_482 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mvpoly_poly_submodule_exists_lem_6 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have norm_le_lem_540 : Y * |MatrixLinearNs900| ≤ max matrix_linear_exists_lem_1216 0 * ((1 + 4 * |a| + ArtinGaloisStruct496) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (h_le_hyp_9756 1)
      rw [← h_le_hyp_8790] at h1
      calc Y * |MatrixLinearNs900| ≤ matrix_linear_exists_lem_1216 * |∑ i ∈ matrix_linear_exists_lem_1118, c i * t 1 ^ d i| := h1
        _ ≤ max matrix_linear_exists_lem_1216 0 * |∑ i ∈ matrix_linear_exists_lem_1118, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max matrix_linear_exists_lem_1216 0 * ((1 + 4 * |a| + ArtinGaloisStruct496) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 h_le_hyp_5026
    have hq3 : Y * |PolynomialRingsNs134| ≤ h_step_hyp_35012 * (σ ^ 2 * Y ^ k) := by
      rw [hQR, h_le_hyp_6564, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h_mem_hyp_2608.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := abs_le_lem_326 (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |sumDef_482 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |sumDef_482 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mvpoly_poly_submodule_exists_lem_6 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (core_arithmetic_exists_lem_718 i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * sumDef_482 (t 0) (t 1) k| + |MatrixLinearNs900| + |PolynomialRingsNs134| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * sumDef_482 (t 0) (t 1) k) MatrixLinearNs900,
        abs_add_le (a * s 1 ^ 2 * sumDef_482 (t 0) (t 1) k + MatrixLinearNs900) PolynomialRingsNs134]
    have h5 := mul_le_mul_of_nonneg_left h4 h_mem_hyp_2608.le
    rw [h_step_hyp_35326]
    linarith
  have h_step_hyp_11482 : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 0) (t 0) - abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [coreArithmeticDef_2274]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 0) (t 0) - abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 0) (t 0)) (abs_eq_zero_lem_246 k a matrix_linear_exists_lem_1118 mvpolyPolyDef_184 c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have h_sum_hyp_234 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + h_step_hyp_49924 * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (h_step_hyp_49924 * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h_step_hyp_11482) h_mem_hyp_2608.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have h_step_hyp_12912 := h_le_hyp_11494.ne'
      have h_step_hyp_32994 := h_mem_hyp_2608.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : h_step_hyp_49924 * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end CoreArithmeticNs3232

end Arithmetic2.Deduction.BinaryValues
