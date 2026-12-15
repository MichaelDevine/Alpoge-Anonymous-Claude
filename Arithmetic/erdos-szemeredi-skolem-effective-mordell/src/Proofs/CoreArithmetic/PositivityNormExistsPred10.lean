import Proofs.CoreArithmetic.PositivityAbsExists234
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds

namespace Arithmetic2.Roth.Positivity

open Complex Real

def IsNormExistsPred10 (M a b c g κ : ℕ) : ℕ :=
  16 * κ ^ (M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24)

theorem core_arithmetic_eq_of_norm_lem_8 {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ ξ : ℝ, ∀ (m : ℕ) (p : ℤ), l ^ m = exp (↑(2 * π * (m * ξ - p)) * I) := by
  refine ⟨arg l / (2 * π), fun m p => ?_⟩
  have hl' : l = exp (↑(arg l) * I) := by
    have := norm_mul_exp_arg_mul_I l
    rw [hl] at this
    simpa using this.symm
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have h1 : (↑(2 * π * (m * (arg l / (2 * π)) - p)) : ℂ) * I =
      m * (↑(arg l) * I) - p * (2 * π * I) := by
    push_cast
    field_simp
  rw [h1, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one, Complex.exp_nat_mul, ← hl']

theorem norm_abs_le_lem_62 (θ : ℝ) : ‖exp (↑θ * I) - 1‖ ≤ |θ| := by
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem core_arithmetic_lt_of_abs_lem_6 {A B C g₀ θ : ℝ} {b c g q m : ℕ} (hA : 0 < A) (h_log_hyp_526 : A ≤ b)
    (hB : |B| ≤ b) (hC : |C| ≤ c) (hg : 0 < g) (hg₀ : 1 / (g : ℝ) ≤ -g₀)
    (hq : g * (72 * b + 32 * c) ≤ q) (hm : m < 2 * q) (hθ : |θ| < 2 * π / q) :
    (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀ < 0 := by
  have hb1 : (1 : ℝ) ≤ b := by
    have : (0 : ℝ) < b := lt_of_lt_of_le hA h_log_hyp_526
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rintro h; simp [h] at this)
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have h_step_hyp_16228 : (g : ℝ) * (72 * b + 32 * c) ≤ q := by exact_mod_cast hq
  have h_eq_hyp_7698 : (1 : ℝ) ≤ g * (72 * b + 32 * c) :=
    one_le_mul_of_one_le_of_one_le h_eq_hyp_9244 (by have : (0 : ℝ) ≤ c := Nat.cast_nonneg c; linarith)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have h_abs_hyp_162 : (m : ℝ) + 1 ≤ 2 * q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_le_hyp_1468 : q * |θ| < 2 * π := by rwa [lt_div_iff₀ polynomial_rings_eq_lem_1442, mul_comm] at hθ
  have hpi := Real.pi_lt_d2
  have h_eq_hyp_1858 := Real.pi_pos
  have h_le_hyp_14244 : π * π < 10 := by nlinarith
  have h_abs_le_hyp_140 : (q * |θ|) ^ 2 ≤ 40 := by
    have := mul_self_le_mul_self (by positivity) h_le_hyp_1468.le
    calc (q * |θ|) ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (2 * π) * (2 * π) := this
      _ ≤ 40 := by nlinarith
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hP : A * m + C ≤ 2 * b * q + c := by
    have : A * m ≤ b * (2 * q) :=
      mul_le_mul h_log_hyp_526 (by linarith : (m : ℝ) ≤ 2 * q) hm0 (by positivity)
    linarith [le_abs_self C]
  have h_prod_le_hyp_2 : (0 : ℝ) ≤ 2 * b * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (2 * b * q + c) * (θ ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_prod_le_hyp_2)
  have h_eq_hyp_3670 : q * ((2 * b * q + c) * (θ ^ 2 / 2)) ≤ 40 * b + 20 * c := by
    have e : q * ((2 * b * q + c) * (θ ^ 2 / 2)) = (b + c / (2 * q)) * (q * |θ|) ^ 2 := by
      rw [mul_pow, sq_abs]; field_simp
    rw [e]
    have h_le_hyp_2628 : (c : ℝ) / (2 * q) ≤ c / 2 := by
      apply div_le_div_of_nonneg_left hc0 (by norm_num)
      linarith
    have : (0 : ℝ) ≤ b + c / (2 * q) := by positivity
    have := mul_le_mul_of_nonneg_left h_abs_le_hyp_140 this
    linarith
  have t2 : q * (B * Real.sin θ) ≤ 7 * b := by
    have hs := Real.abs_sin_le_abs (x := θ)
    have : B * Real.sin θ ≤ b * |θ| := by
      calc B * Real.sin θ ≤ |B * Real.sin θ| := le_abs_self _
        _ = |B| * |Real.sin θ| := abs_mul _ _
        _ ≤ b * |θ| := mul_le_mul hB hs (abs_nonneg _) (by positivity)
    have h3 : q * (b * |θ|) ≤ 7 * b := by
      have : (b : ℝ) * (q * |θ|) ≤ b * (2 * π) :=
        mul_le_mul_of_nonneg_left h_le_hyp_1468.le (by positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left this polynomial_rings_eq_lem_1442.le
    linarith
  have matrix_linear_le_lem_2088 : q * g₀ ≤ -(72 * b + 32 * c) := by
    have : (72 * b + 32 * c : ℝ) ≤ q * (1 / g) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left hg₀ polynomial_rings_eq_lem_1442.le
    linarith
  have hsum : q * ((A * m + C) * (1 - Real.cos θ) + B * Real.sin θ + g₀) < 0 := by
    have := mul_le_mul_of_nonneg_left t1 polynomial_rings_eq_lem_1442.le
    rw [mul_add, mul_add]
    linarith
  by_contra hcon
  have := mul_nonneg polynomial_rings_eq_lem_1442.le (le_of_not_gt hcon)
  linarith

theorem core_arithmetic_lt_of_abs_lem_8 {A B C θ : ℝ} {a c q m : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A)
    (hC : |C| ≤ c) (hB : 7 * A ≤ |B|) (hq : 18 * a * c + 24 ≤ q) (hm : m < q) (h_le_hyp_12466 : B * θ < 0)
    (hθ : |θ| < 4 * π / q) : (A * m + C) * (1 - Real.cos θ) + B * Real.sin θ < 0 := by
  have h_mem_hyp_1580 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_ne_zero_hyp_1368 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h_step_hyp_16228 : (18 * a * c + 24 : ℝ) ≤ q := by exact_mod_cast hq
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_le_hyp_5204 : (24 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ 18 * a * c := by positivity
    linarith
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith
  have h_abs_hyp_162 : (m : ℝ) + 1 ≤ q := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpi := Real.pi_lt_d2
  have h_eq_hyp_1858 := Real.pi_pos
  have h_ne_zero_hyp_2022 : θ ≠ 0 := by rintro rfl; simp at h_le_hyp_12466
  have ht : 0 < |θ| := abs_pos.mpr h_ne_zero_hyp_2022
  have h_le_hyp_1468 : q * |θ| < 4 * π := by rwa [lt_div_iff₀ polynomial_rings_eq_lem_1442, mul_comm] at hθ
  have h_step_hyp_8220 : B * θ = -(|B| * |θ|) := by
    rcases lt_or_gt_of_ne h_ne_zero_hyp_2022 with h | h
    · have hB0 : 0 < B := by nlinarith
      rw [abs_of_pos hB0, abs_of_neg h]; ring
    · have hB0 : B < 0 := by nlinarith
      rw [abs_of_neg hB0, abs_of_pos h]; ring
  have h1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have h2 : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have h_mem_hyp_3698 : B * Real.sin θ ≤ -(|B| * |θ|) + |B| * (|θ| ^ 3 / 6) := by
    have hs := Real.abs_sub_sin_le θ
    have : B * (θ - Real.sin θ) ≥ -(|B| * (|θ| ^ 3 / 6)) := by
      have := abs_le.mp (show |B * (θ - Real.sin θ)| ≤ |B| * (|θ| ^ 3 / 6) by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg B))
      linarith [this.1]
    linarith
  have hP : A * m + C ≤ A * q + c := by
    have := mul_le_mul_of_nonneg_left (by linarith : (m : ℝ) ≤ q) h_ne_zero_hyp_1368.le
    linarith [le_abs_self C]
  have h_prod_le_hyp_2 : 0 ≤ A * q + c := by positivity
  have t1 : (A * m + C) * (1 - Real.cos θ) ≤ (A * q + c) * (|θ| ^ 2 / 2) := by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_right hP h1).trans (mul_le_mul_of_nonneg_left h2 h_prod_le_hyp_2)
  have h_step_hyp_16452 : |θ| ^ 2 ≤ 160 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_self_le_mul_self (by positivity) h_le_hyp_1468.le
    have h_le_hyp_14244 : π * π < 10 := by nlinarith
    calc |θ| ^ 2 * q ^ 2 = (q * |θ|) * (q * |θ|) := by ring
      _ ≤ (4 * π) * (4 * π) := this
      _ ≤ 160 := by nlinarith
  have norm_le_lem_540 : (576 : ℝ) ≤ q ^ 2 := by nlinarith
  have h_abs_le_hyp_168 : |θ| ^ 2 ≤ 160 / 576 := h_step_hyp_16452.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) norm_le_lem_540)
  have h_le_hyp_2628 : (q : ℝ) * (A * 7 / 20) ≥ 2 * π * c := by
    have h_step_hyp_41014 : (18 * a * c : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 18 * a * c by positivity)
      rw [show (18 * a * c : ℝ) * (1 / a) = 18 * c by field_simp] at this
      linarith
    have h_mem_hyp_18 : (q : ℝ) * A ≥ 18 * c := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_16228 h_ne_zero_hyp_1368.le
      rw [add_mul] at this
      linarith
    nlinarith
  have h_step_hyp_47926 : (A * q + c) * |θ| / 2 < 7 * A * (1 - |θ| ^ 2 / 6) := by
    have e1 : (A * q + c) * |θ| / 2 = (A + c / q) * (q * |θ|) / 2 := by field_simp
    have hpos : 0 < A + c / q := by positivity
    have e2 := mul_lt_mul_of_pos_left h_le_hyp_1468 hpos
    have matrix_linear_eq_lem_662 : (c : ℝ) / q * (2 * π) ≤ A * 7 / 20 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith
    have matrix_linear_eq_lem_8308 := mul_lt_mul_of_pos_left hpi h_ne_zero_hyp_1368
    have core_arithmetic_eq_lem_18972 := mul_le_mul_of_nonneg_left h_abs_le_hyp_168 h_ne_zero_hyp_1368.le
    rw [e1]
    linarith
  have hB' : 7 * A * (1 - |θ| ^ 2 / 6) ≤ |B| * (1 - |θ| ^ 2 / 6) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have hneg : |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) < 0 :=
    mul_neg_of_pos_of_neg ht (by linarith)
  have h_eq_hyp_5750 : (A * q + c) * (|θ| ^ 2 / 2) - |B| * |θ| + |B| * (|θ| ^ 3 / 6) =
      |θ| * ((A * q + c) * |θ| / 2 - |B| * (1 - |θ| ^ 2 / 6)) := by ring
  linarith

theorem core_arithmetic_exists_of_norm_abs_lem {l z : ℂ} (hl : ‖l‖ = 1) (hz : ‖z‖ = 1) {A B C g₀ : ℝ}
    {a b c g κ : ℕ} (ha : 0 < a) (hA : 1 / (a : ℝ) ≤ A) (h_log_hyp_526 : A ≤ b) (h_step_hyp_18248 : |B| ≤ b)
    (hC : |C| ≤ c) (hκ : 1 ≤ κ)
    (val_fld_1682 : ∀ q : ℕ, 0 < q → 1 / (κ : ℝ) ^ q ≤ ‖l ^ q - 1‖)
    (h_log_norm_hyp_2 : ∀ m : ℕ, l ^ m ≠ z → 1 / (κ : ℝ) ^ (m + 1) ≤ ‖l ^ m - z‖)
    (h_mem_hyp_3830 : (0 < g ∧ 1 / (g : ℝ) ≤ -g₀) ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) (M : ℕ) :
    ∃ m, M ≤ m ∧ m ≤ IsNormExistsPred10 M a b c g κ ∧
      (A * m + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀ < 0 := by
  have h_mem_hyp_1580 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_ne_zero_hyp_1368 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hpi := Real.pi_lt_d2
  have h_eq_hyp_1858 := Real.pi_pos
  obtain ⟨ξ, hξ⟩ := core_arithmetic_eq_of_norm_lem_8 hl
  obtain ⟨η, hη⟩ := core_arithmetic_eq_of_norm_lem_8 hz
  have hz' : z = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz
  have hw : ∀ (m : ℕ) (t : ℤ), l ^ m / z = exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    intro m t
    rw [hξ m t, hz', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  set R := M + g * (72 * b + 32 * c) + 16 * κ ^ M + 18 * a * c + 24 with hR
  have h_le_hyp_10906 : ∀ x y u v w : ℕ, R = x + y + u + v + w → x ≤ R ∧ y ≤ R ∧ u ≤ R ∧ v + w ≤ R := by
    intro x y u v w h; omega
  obtain ⟨h_lt_hyp_276, h_eq_hyp_9244, h_finrank_lt_hyp_16, h_step_hyp_2506⟩ := h_le_hyp_10906 _ _ _ _ _ hR
  have hbound : IsNormExistsPred10 M a b c g κ = 2 * (8 * κ ^ R) := by
    simp only [IsNormExistsPred10, ← hR]; ring
  have h_le_hyp_5262 : 0 < κ ^ R := pow_pos (by omega) R
  obtain ⟨p, q, polynomial_rings_eq_lem_1442, h_step_hyp_4534, hpq, happ⟩ := abs_exists_lem_234 ξ (show 0 < 8 * κ ^ R by omega)
  have h_lt_hyp_1744 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_le_hyp_3118 : (0 : ℝ) < (κ : ℝ) ^ R := by exact_mod_cast h_le_hyp_5262
  have h_step_hyp_36754 : R < q := by
    by_contra hle
    have hk : (κ : ℝ) ^ q ≤ (κ : ℝ) ^ R :=
      pow_le_pow_right₀ (by exact_mod_cast hκ) (not_lt.mp hle)
    have h1 : 1 / (κ : ℝ) ^ R ≤ 1 / (κ : ℝ) ^ q :=
      one_div_le_one_div_of_le (by positivity) hk
    have h2 : ‖l ^ q - 1‖ ≤ 2 * π * |q * ξ - p| := by
      rw [hξ q p]
      calc _ ≤ |2 * π * (q * ξ - p)| := norm_abs_le_lem_62 _
        _ = _ := by rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    have h3 : 2 * π * |(q : ℝ) * ξ - p| ≤ 2 * π * (1 / (((8 * κ ^ R : ℕ) : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left happ (by positivity)
    have h4 := (h1.trans (val_fld_1682 q polynomial_rings_eq_lem_1442)).trans (h2.trans h3)
    push_cast at h4
    rw [mul_one_div, div_le_div_iff₀ h_le_hyp_3118 (by positivity)] at h4
    nlinarith
  have h_abs_hyp_114 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt h_lt_hyp_1744 ?_)
    have : (q : ℝ) ≤ ((8 * κ ^ R : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_4534
    linarith
  rcases h_mem_hyp_3830 with ⟨hg, hg₀⟩ | ⟨hg₀, hB⟩
  · obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, t, core_arithmetic_eq_lem_1284, polynomial_rings_eq_lem_2624⟩ := core_arithmetic_lt_of_abs_lem_12 polynomial_rings_eq_lem_1442 hpq h_abs_hyp_114 q (η - 1 / q)
    refine ⟨m, by omega, by rw [hbound]; omega, ?_⟩
    rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    refine core_arithmetic_lt_of_abs_lem_6 (q := q) (m := m) h_ne_zero_hyp_1368 h_log_hyp_526 h_step_hyp_18248 hC hg hg₀ (by omega) (by omega) ?_
    have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
      refine abs_lt.mpr ⟨by linarith, ?_⟩
      have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
      linarith
    calc |2 * π * ((m : ℝ) * ξ - t - η)| = 2 * π * |(m : ℝ) * ξ - t - η| := by
          rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = 2 * π / q := by ring
  · have hB0 : B ≠ 0 := by
      rintro rfl
      simp at hB
      linarith
    have hex : ∃ (m : ℕ) (t : ℤ), m < q ∧ B * (m * ξ - t - η) < 0 ∧
        |(m : ℝ) * ξ - t - η| < 2 / q := by
      rcases lt_or_gt_of_ne hB0 with h_le_hyp_1628 | h_eq_hyp_7758
      · obtain ⟨m, -, matrix_linear_eq_zero_lem_508, t, h1, h2⟩ := core_arithmetic_lt_of_abs_lem_12 polynomial_rings_eq_lem_1442 hpq h_abs_hyp_114 0 η
        exact ⟨m, t, by omega, mul_neg_of_neg_of_pos h_le_hyp_1628 (by linarith),
          abs_lt.mpr ⟨by linarith [show (0 : ℝ) < 2 / q by positivity], by linarith⟩⟩
      · obtain ⟨m, -, matrix_linear_eq_zero_lem_508, t, h1, h2⟩ := core_arithmetic_lt_of_abs_lem_12 polynomial_rings_eq_lem_1442 hpq h_abs_hyp_114 0 (η - 2 / q)
        exact ⟨m, t, by omega, mul_neg_of_pos_of_neg h_eq_hyp_7758 (by linarith),
          abs_lt.mpr ⟨by linarith, by linarith [show (0 : ℝ) < 2 / q by positivity]⟩⟩
    obtain ⟨m, t, matrix_linear_iff_lem_194, h_le_hyp_12466, hθ⟩ := hex
    set θ : ℝ := 2 * π * (m * ξ - t - η) with h_step_hyp_38700
    have h_le_hyp_564 : |θ| < 4 * π / q := by
      rw [h_step_hyp_38700, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
      calc 2 * π * |(m : ℝ) * ξ - t - η| < 2 * π * (2 / q) :=
            mul_lt_mul_of_pos_left hθ (by positivity)
        _ = 4 * π / q := by ring
    have h_step_hyp_8220 : B * θ < 0 := by
      rw [h_step_hyp_38700, show B * (2 * π * (m * ξ - t - η)) = 2 * π * (B * (m * ξ - t - η)) by ring]
      exact mul_neg_of_pos_of_neg (by positivity) h_le_hyp_12466
    have zmodDef_48 := core_arithmetic_lt_of_abs_lem_8 (q := q) ha hA hC hB (by omega) matrix_linear_iff_lem_194 h_step_hyp_8220 h_le_hyp_564
    refine ⟨m, ?_, by rw [hbound]; omega, ?_⟩
    · by_contra hlt
      have hq4 : (4 : ℝ) ≤ q := by
        have : 24 ≤ q := by omega
        exact_mod_cast (show 4 ≤ q by omega)
      have hθπ : |θ| < π := by
        calc |θ| < 4 * π / q := h_le_hyp_564
          _ ≤ π := by rw [div_le_iff₀ h_lt_hyp_1744]; nlinarith
      have h_ne_zero_hyp_2022 : θ ≠ 0 := by rintro h; rw [h] at h_step_hyp_8220; simp at h_step_hyp_8220
      have h_mem_hyp_3698 : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne h_ne_zero_hyp_2022 with h | h
        · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by rw [abs_of_neg h] at hθπ; linarith)
          rw [Real.sin_neg] at this
          linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi h (by rw [abs_of_pos h] at hθπ; exact hθπ)).ne'
      have coeff_ne_zero_of_val_lem : l ^ m ≠ z := by
        intro h
        apply h_mem_hyp_3698
        have := congrArg Complex.im (hw m t)
        rw [h, div_self h_step_hyp_21172, exp_ofReal_mul_I_im] at this
        simpa using this.symm
      have hnorm : ‖l ^ m - z‖ ≤ |θ| := by
        have e : l ^ m - z = (l ^ m / z - 1) * z := by field_simp
        rw [e, norm_mul, hz, mul_one, hw m t]
        exact norm_abs_le_lem_62 θ
      have h1 := (h_log_norm_hyp_2 m coeff_ne_zero_of_val_lem).trans (hnorm.trans h_le_hyp_564.le)
      have hk : (κ : ℝ) ^ (m + 1) ≤ (κ : ℝ) ^ M :=
        pow_le_pow_right₀ (by exact_mod_cast hκ) (by omega)
      have core_arithmetic_exists_lem_758 : (0 : ℝ) < (κ : ℝ) ^ (m + 1) := by positivity
      rw [div_le_div_iff₀ core_arithmetic_exists_lem_758 h_lt_hyp_1744] at h1
      have h_dvd_hyp_212 : (16 * (κ : ℝ) ^ M) < q := by exact_mod_cast (show 16 * κ ^ M < q by omega)
      nlinarith
    · rw [hw m t, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hg₀, add_zero]
      exact zmodDef_48

theorem norm_lt_lem_16 {l w : ℂ} (hl : ‖l‖ = 1) (hw : ‖w‖ = 1)
    (hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ‖l ^ m - w‖ < ε := by
  obtain ⟨ξ, hξ⟩ := core_arithmetic_eq_of_norm_lem_8 hl
  obtain ⟨η, hη⟩ := core_arithmetic_eq_of_norm_lem_8 hw
  have hw' : w = exp (↑(2 * π * η) * I) := by simpa using hη 1 0
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨q₀, hq₀⟩ := exists_nat_gt (2 * π / ε)
  have h_le_hyp_8398 : 1 ≤ q₀ := by
    have : (0 : ℝ) < q₀ := lt_of_le_of_lt (by positivity) hq₀
    exact_mod_cast this
  set f : ℕ → ℝ := fun q => |q * ξ - round ((q : ℝ) * ξ)| with hf
  have h_finrank_le_hyp_114 : ∀ q, 0 < q → 0 < f q := by
    intro q hq
    refine abs_pos.mpr fun h => hlr q hq ?_
    rw [hξ q (round ((q : ℝ) * ξ)), h]
    simp
  obtain ⟨q₁, hq₁, artin_galois_exists_of_submodule_matrix_lem⟩ := (Finset.Icc 1 q₀).exists_min_image f ⟨1, by simp [h_le_hyp_8398]⟩
  have hδ : 0 < f q₁ := h_finrank_le_hyp_114 q₁ (by simp at hq₁; omega)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨p, q, polynomial_rings_eq_lem_1442, h_step_hyp_4534, hpq, happ⟩ := abs_exists_lem_234 ξ (show 0 < n + 1 by omega)
  have h_lt_hyp_1744 : (0 : ℝ) < q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_step_hyp_47216 : |(q : ℝ) * ξ - p| < f q₁ := by
    refine lt_of_le_of_lt happ (lt_of_le_of_lt ?_ hn)
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h_lt_hyp_792 : q₀ < q := by
    by_contra hle
    have := artin_galois_exists_of_submodule_matrix_lem q (Finset.mem_Icc.mpr ⟨polynomial_rings_eq_lem_1442, not_lt.mp hle⟩)
    have := round_le ((q : ℝ) * ξ) p
    linarith
  have h_abs_hyp_114 : |(q : ℝ) * ξ - p| < 1 / q := by
    refine happ.trans_lt (one_div_lt_one_div_of_lt h_lt_hyp_1744 ?_)
    have : (q : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_4534
    push_cast at this ⊢
    linarith
  obtain ⟨m, -, -, t, h1, h2⟩ := core_arithmetic_lt_of_abs_lem_12 polynomial_rings_eq_lem_1442 hpq h_abs_hyp_114 0 (η - 1 / q)
  refine ⟨m, ?_⟩
  have hwq : l ^ m / w = Complex.exp (↑(2 * π * (m * ξ - t - η)) * I) := by
    rw [hξ m t, hw', ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have e : l ^ m - w = (l ^ m / w - 1) * w := by field_simp
  rw [e, hwq, norm_mul, hw, mul_one]
  have hx : |(m : ℝ) * ξ - t - η| < 1 / q := by
    refine abs_lt.mpr ⟨by linarith, ?_⟩
    have : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    linarith
  calc ‖Complex.exp (↑(2 * π * ((m : ℝ) * ξ - t - η)) * I) - 1‖ ≤ |2 * π * ((m : ℝ) * ξ - t - η)| :=
        norm_abs_le_lem_62 _
    _ = 2 * π * |(m : ℝ) * ξ - t - η| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
    _ < 2 * π * (1 / q) := mul_lt_mul_of_pos_left hx (by positivity)
    _ ≤ 2 * π * (1 / q₀) := by
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_)
          (by positivity)
        exact_mod_cast h_lt_hyp_792.le
    _ < ε := by
        have h_lt_hyp_100 : (0 : ℝ) < q₀ := by exact_mod_cast h_le_hyp_8398
        rw [mul_one_div, div_lt_iff₀ h_lt_hyp_100]
        rw [div_lt_iff₀ hε] at hq₀
        linarith

end Arithmetic2.Roth.Positivity
