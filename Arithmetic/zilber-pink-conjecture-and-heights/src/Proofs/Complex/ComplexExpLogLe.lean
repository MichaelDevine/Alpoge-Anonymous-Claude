import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Complex.ComplexLog

namespace AuxNs288
namespace AuxNs1312

open Complex

private lemma aux_le_lem_8274 (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (aux_sym_9303 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (aux_sym_9449 : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (h_step_37854 : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have h_step_25146 : 0 < L := by linarith
  have h_step_30515 : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have h_step_9496 : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ h_step_25146.ne'
  have h_step_15953 : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ h_step_30515.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr h_step_25146.le
  have aux_sym_6142 : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr h_step_30515.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left aux_sym_9303 hm0, h_step_9496]
  have aux_sym_6640 : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK aux_sym_6142, h_step_15953]
  have aux_sym_3668 : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have aux_sym_969 : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [aux_sym_6640, aux_sym_6142]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, h_step_9496, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, h_step_9496, mul_one]
  have aux_sym_3508 : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have h_step_31304 : u * L * m = u := by rw [mul_assoc, h_step_9496, mul_one]
  have aux_sym_2616 := mul_le_mul_of_nonneg_left hm1 hs0
  have aux_sym_9157 := mul_le_mul_of_nonneg_left aux_sym_3668 hs0
  have aux_sym_3991 := mul_le_mul_of_nonneg_left aux_sym_6640 aux_sym_9449
  have aux_sym_2362 := mul_le_mul_of_nonneg_left aux_sym_969 aux_sym_9449
  have aux_sym_1203 := mul_le_mul_of_nonneg_left aux_sym_6640 h_step_25146.le
  have h_step_49911 := mul_le_mul_of_nonneg_left aux_sym_9303 hs0
  have aux_sym_799 : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have aux_sym_8244 : 0 ≤ t * k := mul_nonneg aux_sym_9449 aux_sym_6142
  have aux_sym_10718 : 0 ≤ t * k ^ 2 := mul_nonneg aux_sym_9449 (sq_nonneg k)
  obtain ⟨aux_sym_995, h_step_8071⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨aux_sym_10149, h_step_9951⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, aux_sym_9176⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have aux_sym_3452 : aux_sym_995 ≤ 3 / 2 * s := by
    rw [h_step_8071]; linarith
  have aux_sym_8874 : aux_sym_10149 + C0 ≤ 3 / 2 * s * L := by
    rw [h_step_9951, aux_sym_9176]; linarith
  have aux_sym_3389 : 0 ≤ C0 := by
    rw [aux_sym_9176]; linarith
  have aux_sym_1930 : 0 ≤ n := by linarith
  have aux_sym_1323 := mul_le_mul_of_nonneg_left aux_sym_3452 hl
  have aux_sym_1492 := mul_le_mul_of_nonneg_left aux_sym_8874 aux_sym_1930
  have aux_sym_4257 := mul_le_mul_of_nonneg_right hn aux_sym_3389
  calc _ = l * aux_sym_995 + n * aux_sym_10149 + C0 := by rw [h_step_8071, h_step_9951, aux_sym_9176, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [aux_sym_1323, aux_sym_1492, aux_sym_4257]

theorem log_le_lem_432 (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    auxDef_10591 l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have h_step_11388 := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have aux_sym_9303 : 7.95 ≤ Real.log x := by
    have h_step_10790 : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have aux_sym_9449 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h_step_10570 : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have h_step_44441 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have h_step_12154 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_step_15171 : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log h_step_12154] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have h_step_14694 : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le h_step_14694
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_step_15930 : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have h_step_37854 : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold auxDef_10591
  exact aux_le_lem_8274 l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs aux_sym_9303 hL2
    aux_sym_9449 ht hu h_step_15930 h_step_37854 hA hB0 hB

end AuxNs1312
end AuxNs288
