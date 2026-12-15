import Proofs.WittSubspace.WittSubspaceWeightsNs4CoreArithmeticEchelon

open Metric
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.WittSubspaceWeightsNs4

private lemma norm_le_lem_414 {s s' : ℂ} (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50)
    (j : ℕ) : ‖s ^ j - s' ^ j‖ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsj : ‖s' ^ j‖ ≤ (1 / 50 : ℝ) ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hs' j
    have hsplit : s ^ (j + 1) - s' ^ (j + 1) = (s ^ j - s' ^ j) * s + s' ^ j * (s - s') := by ring
    calc ‖s ^ (j + 1) - s' ^ (j + 1)‖
        ≤ ‖s ^ j - s' ^ j‖ * ‖s‖ + ‖s' ^ j‖ * ‖s - s'‖ := by
          rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖ * (1 / 50) + (1 / 50 : ℝ) ^ j * ‖s - s'‖ := by
          gcongr
      _ = 50 * (((j + 1 : ℕ) : ℝ) * (1 / 50 : ℝ) ^ (j + 1)) * ‖s - s'‖ := by
          push_cast; ring

private lemma norm_le_of_has_sum_lem_4 {p : ℕ → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) {s s' A A' : ℂ}
    (hs : ‖s‖ ≤ 1 / 50) (hs' : ‖s'‖ ≤ 1 / 50) (hA : HasSum (fun j => p j * s ^ j) A)
    (hA' : HasSum (fun j => p j * s' ^ j) A') : ‖A - A'‖ ≤ 2 * ‖s - s'‖ := by
  have h_eq_hyp_9550 : HasSum (fun j : ℕ => 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j))
      (50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 50)
      (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)).mul_left (50 * ‖s - s'‖)
  have hle := (hA.sub hA').norm_le_of_bounded h_eq_hyp_9550 fun j => by
    rw [← mul_sub, norm_mul]
    calc ‖p j‖ * ‖s ^ j - s' ^ j‖ ≤ 1 * (50 * (j * (1 / 50 : ℝ) ^ j) * ‖s - s'‖) :=
          mul_le_mul (hp j) (norm_le_lem_414 hs hs' j) (norm_nonneg _) zero_le_one
      _ = 50 * ‖s - s'‖ * ((j : ℝ) * (1 / 50 : ℝ) ^ j) := by ring
  have zmodDef_48 : 50 * ‖s - s'‖ * ((1 / 50 : ℝ) / (1 - 1 / 50) ^ 2) = 2500 / 2401 * ‖s - s'‖ := by
    ring
  have := norm_nonneg (s - s')
  linarith

private lemma has_sum_coeff_eq_lem_2 {y : ℂ⸨X⸩} {k : ℕ} {t a : ℂ} (ht : t ≠ 0)
    (hy : ∀ n < -(k : ℤ), y.coeff n = 0) (h : HasSum (fun n : ℤ => y.coeff n * t ^ n) a) :
    HasSum (fun j : ℕ => y.coeff ((j : ℤ) - k) * t ^ j) (a * t ^ k) := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - k) := fun i j hij => by
    simpa using hij
  have witt_subspace_eq_zero_lem_174 : ∀ n ∉ Set.range (fun j : ℕ => (j : ℤ) - k), y.coeff n * t ^ n = 0 := by
    intro n hn
    have hlt : n < -(k : ℤ) := by
      by_contra IsSumExistsPred28
      exact hn ⟨(n + k).toNat, by simp only; omega⟩
    simp [hy n hlt]
  have h' := ((hinj.hasSum_iff witt_subspace_eq_zero_lem_174).mpr h).mul_right (t ^ k)
  convert h' using 2 with j
  simp only [Function.comp_apply]
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht)]

private lemma has_sum_eq_lem_16 (p : ℕ → ℂ) : HasSum (fun j => p j * (0 : ℂ) ^ j) (p 0) := by
  convert hasSum_single (f := fun j => p j * (0 : ℂ) ^ j) 0 (fun j hj => by simp [hj]) using 1
  simp

theorem core_arithmetic_eq_lem_3124 : IsHasSumCoeffNormLePred := by
  intro k y z s s' a b hy hz h_step_hyp_4652 h_le_hyp_14420 hst
  obtain ⟨⟨h_step_hyp_20018, hs0⟩, hya, hzb⟩ := hst s (by simp)
  obtain ⟨⟨h_step_hyp_21362, h_mvpoly_poly_ne_zero_hyp_22⟩, h_step_hyp_16952, h_mem_hyp_976⟩ := hst s' (by simp)
  rw [mem_ball_zero_iff] at h_step_hyp_20018 h_step_hyp_21362
  have hs : ‖s‖ ≤ 1 / 50 := h_step_hyp_20018.le
  have hs' : ‖s'‖ ≤ 1 / 50 := h_step_hyp_21362.le
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0
  have h_ne_zero_hyp_1078 : s' ≠ 0 := h_mvpoly_poly_ne_zero_hyp_22
  set P : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - k) with hP
  set Q : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - (k + 1 : ℕ)) with hQ
  have hPb : ∀ j, ‖P j‖ ≤ 1 := fun j => h_step_hyp_4652 _
  have hQb : ∀ j, ‖Q j‖ ≤ 1 := fun j => h_le_hyp_14420 _
  have hP0 : P 0 = 1 := by simpa [hP] using hy.1
  have h_ne_zero_hyp_604 : Q 0 = 1 := by simpa [hQ] using hz.1
  have h_step_hyp_32108 := has_sum_coeff_eq_lem_2 h_ne_zero_hyp_1960 hy.2 hya
  have h_eq_hyp_78 := has_sum_coeff_eq_lem_2 h_ne_zero_hyp_1078 hy.2 h_step_hyp_16952
  have h_le_hyp_12500 := has_sum_coeff_eq_lem_2 h_ne_zero_hyp_1960 hz.2 hzb
  have h_eq_hyp_6314 := has_sum_coeff_eq_lem_2 h_ne_zero_hyp_1078 hz.2 h_mem_hyp_976
  have h_step_hyp_21172 : ‖(0 : ℂ)‖ ≤ 1 / 50 := by norm_num
  have sum_ne_zero_of_abs_lem : ∀ {p : ℕ → ℂ} {u A : ℂ}, (∀ j, ‖p j‖ ≤ 1) → p 0 = 1 → ‖u‖ ≤ 1 / 50 →
      HasSum (fun j => p j * u ^ j) A → 24 / 25 ≤ ‖A‖ ∧ ‖A‖ ≤ 26 / 25 := by
    intro p u A hpb hp0 hu hA
    have h := norm_le_of_has_sum_lem_4 hpb hu h_step_hyp_21172 hA (has_sum_eq_lem_16 p)
    rw [hp0, sub_zero] at h
    have h1 := norm_sub_norm_le A 1
    have h2 := norm_sub_norm_le 1 A
    rw [norm_sub_rev 1 A, norm_one] at h2
    rw [norm_one] at h1
    constructor <;> linarith
  obtain ⟨h_eq_hyp_9586, -⟩ := sum_ne_zero_of_abs_lem hPb hP0 hs h_step_hyp_32108
  obtain ⟨-, h_step_hyp_25338⟩ := sum_ne_zero_of_abs_lem hPb hP0 hs' h_eq_hyp_78
  obtain ⟨h_step_hyp_17022, h_step_hyp_54064⟩ := sum_ne_zero_of_abs_lem hQb h_ne_zero_hyp_604 hs' h_eq_hyp_6314
  have h_step_hyp_55956 := norm_le_of_has_sum_lem_4 hPb hs hs' h_step_hyp_32108 h_eq_hyp_78
  have h_step_hyp_33460 := norm_le_of_has_sum_lem_4 hQb hs hs' h_le_hyp_12500 h_eq_hyp_6314
  have key : (s - s') * (a * s ^ k) * (b * s' ^ (k + 1)) =
      -(s' * ((a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
        a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1)))) := by
    ring
  have hnorm : ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ = ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) *
      (b * s' ^ (k + 1)) - a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ := by
    rw [← norm_mul (s - s'), ← norm_mul ((s - s') * (a * s ^ k)), key, norm_neg, norm_mul s']
  have mvpoly_poly_ideal_exists_lem_42 : ‖s'‖ * ‖(a * s ^ k - a * s' ^ k) * (b * s' ^ (k + 1)) -
      a * s' ^ k * (b * s ^ (k + 1) - b * s' ^ (k + 1))‖ ≤
      1 / 50 * (2 * ‖s - s'‖ * (26 / 25) + 26 / 25 * (2 * ‖s - s'‖)) := by
    refine mul_le_mul hs' ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
    rw [norm_mul (a * s ^ k - a * s' ^ k), norm_mul (a * s' ^ k)]
    gcongr
  have hlo : ‖s - s'‖ * (24 / 25) * (24 / 25) ≤ ‖s - s'‖ * ‖a * s ^ k‖ * ‖b * s' ^ (k + 1)‖ := by
    gcongr
  have he := norm_nonneg (s - s')
  have witt_subspace_eq_zero_lem_174 : ‖s - s'‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp witt_subspace_eq_zero_lem_174)

end Arithmetic2.MilnorWood.WittSubspaceWeightsNs4
