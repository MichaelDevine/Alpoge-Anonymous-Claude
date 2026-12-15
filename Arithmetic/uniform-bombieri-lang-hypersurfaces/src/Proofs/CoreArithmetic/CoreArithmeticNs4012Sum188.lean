import Mathlib
import Proofs.CombinatoricsGraph.CoreArithmeticNs4012MatrixLinearMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

noncomputable def sumDef_188 (p n : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)

noncomputable def sumDef_414 (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * sumDef_188 p n (t - (j : ℂ) / (n : ℂ))

noncomputable def coreArithmeticDef_2484 (n : ℕ) (t : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * (n : ℂ) * t)

theorem core_arithmetic_eq_lem_15516 (p n : ℕ) (u : ℂ) : sumDef_188 p n (u + 1) = sumDef_188 p n u := by
  unfold sumDef_188
  refine Finset.sum_congr rfl fun i _ => ?_
  have : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * (u + 1) =
      2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u +
        (((i : ℤ) - p : ℤ) : ℂ) * (2 * Real.pi * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem core_arithmetic_lt_lem_370 (φ : ℂ → ℂ) (p n : ℕ) (t : ℂ) : sumDef_414 φ p n (t + 1) = sumDef_414 φ p n t := by
  unfold sumDef_414
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_sub_right_comm, core_arithmetic_eq_lem_15516]

theorem core_arithmetic_dvd_lem_146 {p n : ℕ} (hn : 0 < n) (e : ℤ) :
    sumDef_188 p n ((e : ℂ) / (n : ℂ)) = if (n : ℤ) ∣ e then (n : ℂ) else 0 := by
  have hω := norm_lt_lem_40 hn
  have h_step_hyp_2520 : matrix_linear_prop_of_mvpoly_poly_lem_2 n ≠ 0 := hω.ne_zero hn.ne'
  have h_abs_hyp_36 : ∀ i : ℕ, Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) *
      ((e : ℂ) / (n : ℂ))) = matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ (-(p : ℤ) * e) * (matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ e) ^ i := by
    intro i
    have h1 : 2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * ((e : ℂ) / (n : ℂ)) =
        ((((i : ℤ) - p) * e : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I / (n : ℂ)) := by push_cast; ring
    rw [h1, Complex.exp_int_mul]
    change matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ (((i : ℤ) - p) * e) = _
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h_step_hyp_2520]
    congr 1; ring
  unfold sumDef_188
  rw [Finset.sum_congr rfl (fun i _ => h_abs_hyp_36 i), ← Finset.mul_sum]
  split_ifs with hdvd
  · have h1 : matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ e = 1 := (hω.zpow_eq_one_iff_dvd e).2 hdvd
    have h2 : matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ (-(p : ℤ) * e) = 1 := by rw [mul_comm, zpow_mul, h1, one_zpow]
    rw [h2, h1]; simp
  · have h1 : matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ e ≠ 1 := fun h => hdvd ((hω.zpow_eq_one_iff_dvd e).1 h)
    rw [geom_sum_eq h1]
    have h2 : (matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ e) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [h2]; simp

theorem core_arithmetic_eq_lem_20490 (φ : ℂ → ℂ) {p n : ℕ} (hn : 0 < n) (l : ℤ) :
    sumDef_414 φ p n ((l : ℂ) / (n : ℂ)) = φ ((((l % n).toNat : ℕ) : ℂ) / (n : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have h_eq_hyp_8402 : (((l % n).toNat : ℕ) : ℤ) = l % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have h_lt_hyp_290 : (l % n).toNat < n := by have := Int.emod_lt_of_pos l hnz; omega
  unfold sumDef_414
  rw [Finset.sum_eq_single (l % n).toNat]
  · have : (l : ℂ) / n - (((l % n).toNat : ℕ) : ℂ) / n = (((l - (((l % n).toNat : ℕ) : ℤ) : ℤ)) : ℂ) / n := by
      push_cast; ring
    rw [this, core_arithmetic_dvd_lem_146 hn, if_pos]
    · field_simp
    · rw [h_eq_hyp_8402]; exact Int.modEq_iff_dvd.1 (Int.mod_modEq l n)
  · intro j hj h_step_hyp_49168
    have : (l : ℂ) / n - (j : ℂ) / n = (((l - j : ℤ)) : ℂ) / n := by push_cast; ring
    rw [this, core_arithmetic_dvd_lem_146 hn, if_neg, mul_zero]
    intro hd
    apply h_step_hyp_49168
    have hjn : j < n := Finset.mem_range.1 hj
    have hm : (j : ℤ) % n = l % n := Int.modEq_iff_dvd.2 hd
    have h1 : (j : ℤ) % n = j := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hjn)
    omega
  · intro h; exact absurd (Finset.mem_range.2 h_lt_hyp_290) h

theorem abs_le_lem_2008 {φ : ℂ → ℂ} {Y : ℝ} (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (q : ℤ) :
    ∀ t : ℂ, |t.im| ≤ Y → φ (t + q) = φ t := by
  induction q using Int.induction_on with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have h1 := hper (t + ((k : ℤ) : ℂ)) (by simpa using ht)
    have : t + (((k : ℤ) + 1 : ℤ) : ℂ) = t + ((k : ℤ) : ℂ) + 1 := by push_cast; ring
    rw [this, h1, ih t ht]
  | pred k ih =>
    intro t ht
    have h1 := hper (t + ((-(k : ℤ) - 1 : ℤ) : ℂ)) (by simpa using ht)
    have : t + ((-(k : ℤ) - 1 : ℤ) : ℂ) + 1 = t + ((-(k : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, this, ih t ht]

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

theorem norm_eq_lem_334 (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h1 : Complex.sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
      ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (Real.sin z.re) ^ 2 * Real.cosh_sq z.im +
    (Real.sinh z.im) ^ 2 * Real.sin_sq_add_cos_sq z.re

theorem core_arithmetic_eq_lem_21006 (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).re = Real.pi * n * z.re := by
  simp [Complex.mul_re]

theorem norm_abs_le_lem_82 (n : ℕ) (z : ℂ) : ((Real.pi : ℂ) * (n : ℂ) * z).im = Real.pi * n * z.im := by
  simp [Complex.mul_im]

theorem norm_abs_le_lem_2 (n : ℕ) (z : ℂ) : |Real.sinh (Real.pi * n * z.im)| ≤ ‖coreArithmeticDef_2484 n z‖ := by
  have h := norm_eq_lem_334 ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [core_arithmetic_eq_lem_21006, norm_abs_le_lem_82] at h
  have h2 : |Real.sinh (Real.pi * n * z.im)| ^ 2 ≤ ‖coreArithmeticDef_2484 n z‖ ^ 2 := by
    rw [sq_abs, coreArithmeticDef_2484, h]; nlinarith [sq_nonneg (Real.sin (Real.pi * n * z.re))]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 h2

theorem norm_le_lem_832 (n : ℕ) (z : ℂ) : ‖coreArithmeticDef_2484 n z‖ ≤ Real.cosh (Real.pi * n * z.im) := by
  have h := norm_eq_lem_334 ((Real.pi : ℂ) * (n : ℂ) * z)
  rw [core_arithmetic_eq_lem_21006, norm_abs_le_lem_82] at h
  have h2 : ‖coreArithmeticDef_2484 n z‖ ^ 2 ≤ Real.cosh (Real.pi * n * z.im) ^ 2 := by
    rw [coreArithmeticDef_2484, h, Real.cosh_sq]
    nlinarith [Real.sin_sq_le_one (Real.pi * n * z.re)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).1 h2

theorem has_deriv_prop_lem_6 (n : ℕ) (t : ℂ) :
    HasDerivAt (coreArithmeticDef_2484 n) (Complex.cos ((Real.pi : ℂ) * n * t) * ((Real.pi : ℂ) * n)) t := by
  have h : HasDerivAt (fun x : ℂ => (Real.pi : ℂ) * n * x) ((Real.pi : ℂ) * n) t := by
    simpa using (hasDerivAt_id' t).const_mul ((Real.pi : ℂ) * (n : ℂ))
  exact h.csin

theorem core_arithmetic_eq_lem_9028 {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    (Real.pi : ℂ) * (n : ℂ) * (t + 1) = ((Real.pi : ℂ) * n * t + Real.pi) + (p : ℂ) * (2 * Real.pi) := by
  rw [hn]; push_cast; ring

theorem deriv_eq_lem_754 {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) : coreArithmeticDef_2484 n (t + 1) = - coreArithmeticDef_2484 n t := by
  unfold coreArithmeticDef_2484
  rw [core_arithmetic_eq_lem_9028 hn, Complex.sin_add_nat_mul_two_pi, Complex.sin_add_pi]

theorem deriv_eq_lem_632 {p n : ℕ} (hn : n = 2 * p + 1) (t : ℂ) :
    deriv (coreArithmeticDef_2484 n) (t + 1) = - deriv (coreArithmeticDef_2484 n) t := by
  rw [(has_deriv_prop_lem_6 n (t + 1)).deriv, (has_deriv_prop_lem_6 n t).deriv, core_arithmetic_eq_lem_9028 hn,
    Complex.cos_add_nat_mul_two_pi, Complex.cos_add_pi]
  ring

theorem deriv_ne_zero_lem_52 {n : ℕ} (hn : 0 < n) {z : ℂ} (h : coreArithmeticDef_2484 n z = 0) : deriv (coreArithmeticDef_2484 n) z ≠ 0 := by
  rw [(has_deriv_prop_lem_6 n z).deriv]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  refine mul_ne_zero ?_ (mul_ne_zero hπ hn')
  intro hc
  have := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * n * z)
  unfold coreArithmeticDef_2484 at h
  rw [h, hc] at this; norm_num at this

theorem core_arithmetic_eq_lem_11868 {n : ℕ} (hn : 0 < n) {z : ℂ} (h : coreArithmeticDef_2484 n z = 0) :
    ∃ k : ℤ, z = (k : ℂ) / (n : ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  refine ⟨k, ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [eq_div_iff hn']
  apply mul_left_cancel₀ hπ
  linear_combination hk

theorem exp_lt_lem_12 : Real.exp Real.pi < 23.5 := by
  have h1 : Real.exp Real.pi < Real.exp 3.1416 := Real.exp_lt_exp.2 Real.pi_lt_d4
  have h2 : Real.exp 3.1416 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp 0.1416 < 1 / (1 - 0.1416) :=
    Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)
  have h4 := Real.exp_one_lt_d9
  have h5 : 0 < Real.exp 1 := Real.exp_pos 1
  have core_arithmetic_eq_lem_23628 : 0 < Real.exp 0.1416 := Real.exp_pos _
  have h7 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 := by
    have := mul_lt_mul'' h4 h4 h5.le h5.le
    exact mul_lt_mul'' this h4 (by positivity) h5.le
  have h_dvd_hyp_98 : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 0.1416 <
      2.7182818286 * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) :=
    mul_lt_mul'' h7 h3 (by positivity) core_arithmetic_eq_lem_23628.le
  rw [h2] at h1
  have : (2.7182818286 : ℝ) * 2.7182818286 * 2.7182818286 * (1 / (1 - 0.1416)) < 23.5 := by norm_num
  linarith

theorem core_arithmetic_le_lem_3688 : Real.cosh Real.pi ≤ 12 := by
  rw [Real.cosh_eq]
  have h1 := exp_lt_lem_12
  have h2 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp _
  have h3 : Real.exp (-Real.pi) * Real.exp Real.pi = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have h5 : Real.exp (-Real.pi) ≤ 1 / 4 := by nlinarith [Real.pi_gt_three]
  linarith

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

theorem exp_norm_abs_le_lem_8 {p n : ℕ} (hn : n = 2 * p + 1) (u : ℂ) :
    ‖sumDef_188 p n u‖ ≤ n * Real.exp (2 * Real.pi * p * |u.im|) := by
  unfold sumDef_188
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.range n, ‖Complex.exp (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u)‖
      ≤ Real.exp (2 * Real.pi * p * |u.im|) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have core_arithmetic_eq_of_has_deriv_lem_2 : (2 * (Real.pi : ℂ) * I * (((i : ℤ) - p : ℤ) : ℂ) * u).re =
        -(2 * Real.pi * ((i : ℝ) - p) * u.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    have hm : |(i : ℝ) - p| ≤ p := by
      rw [abs_le]
      have : (i : ℝ) ≤ 2 * p := by
        have : i ≤ 2 * p := by omega
        exact_mod_cast this
      constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h1 : -(((i : ℝ) - p) * u.im) ≤ |((i : ℝ) - p) * u.im| := neg_le_abs _
    have h2 : |((i : ℝ) - p) * u.im| ≤ p * |u.im| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    nlinarith [Real.pi_pos]
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem exp_norm_abs_le_lem_12 (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {ε : ℝ}
    (coreArithmeticDef_2740 : ∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) (t : ℂ) :
    ‖sumDef_414 φ p n t‖ ≤ n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast core_arithmetic_le_lem_1142
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (coreArithmeticDef_2740 0 core_arithmetic_le_lem_1142)
  unfold sumDef_414
  rw [norm_mul]
  have hE := Real.exp_pos (2 * Real.pi * p * |t.im|)
  have h1 : ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * sumDef_188 p n (t - (j : ℂ) / (n : ℂ))‖ ≤
      n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|))) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.range n, ‖φ ((j : ℂ) / (n : ℂ)) * sumDef_188 p n (t - (j : ℂ) / (n : ℂ))‖ ≤
        ε * (n * Real.exp (2 * Real.pi * p * |t.im|)) := by
      intro j hj
      rw [norm_mul]
      have hk := exp_norm_abs_le_lem_8 hn (t - (j : ℂ) / (n : ℂ))
      have core_arithmetic_eq_of_has_deriv_lem : (t - (j : ℂ) / (n : ℂ)).im = t.im := by
        have : (j : ℂ) / (n : ℂ) = (((j : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
        rw [this, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [core_arithmetic_eq_of_has_deriv_lem] at hk
      exact mul_le_mul (coreArithmeticDef_2740 j (Finset.mem_range.1 hj)) hk (norm_nonneg _) hε
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ j ∈ Finset.range n, φ ((j : ℂ) / (n : ℂ)) * sumDef_188 p n (t - (j : ℂ) / (n : ℂ))‖
      ≤ 1 / (n : ℝ) * (n * (ε * (n * Real.exp (2 * Real.pi * p * |t.im|)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = n * ε * Real.exp (2 * Real.pi * p * |t.im|) := by field_simp

theorem core_arithmetic_eq_zero_of_abs_lem (φ : ℂ → ℂ) {p n : ℕ} (hn : n = 2 * p + 1) {Y : ℝ} (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) {z : ℂ} (hz : coreArithmeticDef_2484 n z = 0) :
    φ z - sumDef_414 φ p n z = 0 ∧ z.im = 0 := by
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142.ne'
  obtain ⟨k, rfl⟩ := core_arithmetic_eq_lem_11868 core_arithmetic_le_lem_1142 hz
  have hnz : (0 : ℤ) < n := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_eq_hyp_8402 : (((k % n).toNat : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hnz.ne')
  have h_le_hyp_916 : (k : ℂ) / n = (((k % n).toNat : ℕ) : ℂ) / n + ((k / n : ℤ) : ℂ) := by
    have h1 : ((k % n : ℤ) : ℂ) + (n : ℂ) * ((k / n : ℤ) : ℂ) = (k : ℂ) := by
      exact_mod_cast Int.emod_add_mul_ediv k n
    have h2 : ((((k % n).toNat : ℕ) : ℤ) : ℂ) = ((k % n : ℤ) : ℂ) := by rw [h_eq_hyp_8402]
    push_cast at h2
    rw [← h1, ← h2]; field_simp
  have core_arithmetic_eq_of_has_deriv_lem : ((((k % n).toNat : ℕ) : ℂ) / n).im = 0 := by
    have : (((k % n).toNat : ℕ) : ℂ) / (n : ℂ) = (((((k % n).toNat : ℕ) : ℝ) / n : ℝ) : ℂ) := by
      push_cast; try rfl
    rw [this, Complex.ofReal_im]
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_eq_lem_20490 φ core_arithmetic_le_lem_1142 k, h_le_hyp_916, abs_le_lem_2008 hper _ _ (by rw [core_arithmetic_eq_of_has_deriv_lem, abs_zero]; exact hY), sub_self]
  · have : (k : ℂ) / (n : ℂ) = (((k : ℝ) / n : ℝ) : ℂ) := by push_cast; try rfl
    rw [this, Complex.ofReal_im]

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012
