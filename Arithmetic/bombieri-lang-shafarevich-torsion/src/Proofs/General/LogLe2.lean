import Mathlib
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank
import Proofs.Norm.NormExpLog2
set_option autoImplicit false

namespace aux_sym_2859

private lemma log_le_lem_495 (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Real.log (2 * M ^ n + 1) ≤ 2 + n * M := by
  have h_step_52482 : 0 < M := by linarith
  have aux_sym_5406 : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM
  have h1 : Real.log (2 * M ^ n + 1) ≤ Real.log (3 * M ^ n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos h_step_52482
    linarith
  have h5 : (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  linarith

theorem aux_lem_21962 : logDef_74 := by
  intro n R₀ hR hκ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 90 * (2 * 2 ^ n * (n + 1) + 3) + 2 := ⟨_, rfl⟩
  refine ⟨1 + K * n + 3 * n, aux_sym_3620.aux_sym_10407 hR (by rw [hK]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear hκ hR
  intro d η s hη hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 2 ^ n * d * (n + 2 + η) + 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ 90 * s * B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈90 * s * B⌉₊ + 1 := ⟨_, rfl⟩
  have h_step_30509 : (M : ℝ) = ⌈90 * s * B⌉₊ + 1 := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_step_30509]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈90 * s * B⌉₊)]
  have h_step_41940 : 90 * s * B ≤ M := by
    rw [h_step_30509]; linarith [Nat.le_ceil (90 * s * B)]
  have h_step_4270 : (M : ℝ) ≤ 90 * s * B + 2 := by
    rw [h_step_30509]; linarith [Nat.ceil_lt_add_one hB0]
  refine ⟨M, by omega, ?_, ?_⟩
  · have aux_sym_5417 := log_le_lem_495 n hM1
    have h_step_17757 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have e2 : (2 + n * M + η : ℝ) ≤ (n + 2 + η) * M := by
      have : η ≤ η * M := by nlinarith
      nlinarith
    have e1 : 2 * 2 ^ n * (d : ℝ) * (Real.log (2 * (M : ℝ) ^ n + 1) + η)
        ≤ 2 * 2 ^ n * d * ((n + 2 + η) * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have aux_sym_7858 : (M : ℝ) * B ≤ M ^ 2 / (90 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have aux_sym_755 : 2 * 2 ^ n * (d : ℝ) * ((n + 2 + η) * M) + 2 < M * B := by
      rw [hB]; nlinarith
    linarith
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = d + η + s + 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX2 : 2 ≤ X := by rw [hX]; linarith
    have h_step_54353 : 0 ≤ X := by linarith
    have h_step_31342 : 8 ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 3
      norm_num at this
      linarith
    have h_step_36948 : 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 2
      norm_num at this
      linarith
    have a1 : (n : ℝ) + 2 + η ≤ (n + 1) * X := by nlinarith
    have a2 : (d : ℝ) * (n + 2 + η) ≤ X * ((n + 1) * X) :=
      mul_le_mul (by rw [hX]; linarith) a1 (by positivity) h_step_54353
    have hBX : B ≤ (2 * 2 ^ n * (n + 1) + 3) * X ^ 2 := by
      have : 2 * 2 ^ n * ((d : ℝ) * (n + 2 + η)) ≤ 2 * 2 ^ n * (X * ((n + 1) * X)) :=
        mul_le_mul_of_nonneg_left a2 (by positivity)
      rw [hB]; nlinarith
    have hsB : s * B ≤ X * ((2 * 2 ^ n * (n + 1) + 3) * X ^ 2) :=
      mul_le_mul (by rw [hX]; linarith) hBX (by rw [hB]; positivity) h_step_54353
    have aux_sym_8470 : (M : ℝ) ≤ K * X ^ 3 := by
      rw [hK]; push_cast; nlinarith
    have hKX : (K : ℝ) ≤ X ^ K := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX2 K)
    have h_step_28705 : (M : ℝ) ^ n ≤ (X ^ K) ^ n * (X ^ 3) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (aux_sym_8470.trans
        (mul_le_mul_of_nonneg_right hKX (by positivity))) n
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul]
    have : 0 ≤ (M : ℝ) ^ n := by positivity
    nlinarith

end aux_sym_2859

