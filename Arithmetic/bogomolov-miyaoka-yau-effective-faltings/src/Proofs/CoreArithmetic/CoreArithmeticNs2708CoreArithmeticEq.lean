import Proofs.CoreArithmetic.CoreArithmeticNs362WittSubspace682

noncomputable section

open PowerSeries Finset

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs2708

open CoreArithmeticNs362

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem core_arithmetic_eq_zero_lem_268 (N : ℕ) : wittSubspaceDef_682 ν r N (0 : PowerSeries R) = 0 := by
  simp [wittSubspaceDef_682]

private theorem core_arithmetic_le_lem_6746 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    wittSubspaceDef_682 ν r (N + 1) (p * q) ≤ wittSubspaceDef_682 ν r N p * wittSubspaceDef_682 ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, core_arithmetic_eq_lem_24262]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, wittSubspaceDef_682 ν r 0 (X * s) = 0 := fun s => by
      simp [wittSubspaceDef_682, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [core_arithmetic_eq_lem_24262, core_arithmetic_eq_lem_24262, core_arithmetic_eq_lem_24262]
    calc r * (r * wittSubspaceDef_682 ν r N (p' * q'))
        ≤ r * (r * (wittSubspaceDef_682 ν r N p' * wittSubspaceDef_682 ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_432 (ν := ν) hr N p' q') hr) hr
      _ = r * wittSubspaceDef_682 ν r N p' * (r * wittSubspaceDef_682 ν r N q') := by ring

private theorem core_arithmetic_le_lem_186 (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : wittSubspaceDef_682 ν r N (p - 1) ≤ x) (hq : wittSubspaceDef_682 ν r N (q - 1) ≤ y) :
    wittSubspaceDef_682 ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := coeff_le_lem_102 (ν := ν) hr N (p - 1)
  have h0q := coeff_le_lem_102 (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := core_arithmetic_le_lem_6774 (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := core_arithmetic_le_lem_6774 (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := core_arithmetic_le_lem_432 (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem core_arithmetic_le_lem_1792 (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : wittSubspaceDef_682 ν r N (p - 1) ≤ x) (n : ℕ) : wittSubspaceDef_682 ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [core_arithmetic_eq_zero_lem_268]
  | succ n ih =>
    rw [pow_succ]
    have := core_arithmetic_le_lem_186 (ν := ν) hr N ih hp
    calc wittSubspaceDef_682 ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem polynomial_rings_le_lem_1748 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem prime_abs_sum_le_lem_4 {q : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg polynomial_rings_eq_lem_1442 _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg polynomial_rings_eq_lem_1442 _
  linarith

private theorem coeff_sum_eq_zero_lem_28 (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem core_arithmetic_le_of_coeff_sum_lem (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (val_fld_5822 : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    wittSubspaceDef_682 ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have val_fld_2864 : 0 < T := by linarith
  have prop_fld_1538 : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have mvpoly_poly_tot_deg_le_lem_206 : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ polynomial_rings_lt_lem_106) (one_le_pow₀ val_fld_5822)) hM
  obtain ⟨r, h_step_hyp_7974⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [h_step_hyp_7974]; positivity
  obtain ⟨η, h_step_hyp_5492⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have h_lt_hyp_1032 : 0 < η := by rw [h_step_hyp_5492]; positivity
  have h_step_hyp_25766 : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 val_fld_5822
  have h_step_hyp_33804 : η ≤ 1 / 2 := by
    rw [h_step_hyp_5492, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_le_hyp_3042 : 2 * a * η ≤ 1 := by
    rw [h_step_hyp_5492, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have h_le_hyp_9306 : 2 * B * r ≤ 1 / 2 := by
    rw [h_step_hyp_7974, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, h_step_hyp_23350⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [h_step_hyp_23350]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, h_step_hyp_29150⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [h_step_hyp_29150]; simp [hW]
  have coreArithmeticDef_2274 : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, h_step_hyp_29150, sum_sub_distrib, sum_const, card_range, h_step_hyp_23350, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeff_sum_eq_zero_lem_28 W (by simp at hk'; omega), mul_zero]
  have h_coeff_le_hyp : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have h_eq_hyp_2952 := congrArg (coeff m) coreArithmeticDef_2274
    rw [coeff_C_mul, map_sub] at h_eq_hyp_2952
    rw [coeff_C_mul, map_sub, hG, ← h_eq_hyp_2952, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, wittSubspaceDef_682 ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [wittSubspaceDef_682, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact h_lt_hyp_1032.le
    | succ n ih =>
      have h_mem_hyp_204 : wittSubspaceDef_682 ν r n W ≤ 2 := by
        have h1 := core_arithmetic_le_lem_6774 (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [h_step_hyp_23350]; ring] at h1
        have h2 := coeff_le_lem_124 (ν := ν) (r := r) hν n
        linarith
      have hSn : wittSubspaceDef_682 ν r n S ≤ 1 / (2 * T) := by
        have h1 := sum_le_lem_168 (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, wittSubspaceDef_682 ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := core_arithmetic_le_lem_1792 (ν := ν) hr0.le n (p := W) (x := η) (by rw [← h_step_hyp_23350]; exact ih) j
          have deriv_coeff_nat_deg_le_lem_6 : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := polynomial_rings_le_lem_1748 h_lt_hyp_1032.le a h_le_hyp_3042
          linarith
        calc wittSubspaceDef_682 ν r n S ≤ ∑ j ∈ range a, wittSubspaceDef_682 ν r n (W ^ j - 1) := by rw [h_step_hyp_29150]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [h_step_hyp_5492]; field_simp; ring
      have hxS : wittSubspaceDef_682 ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (core_arithmetic_le_lem_6746 (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (coeff_le_lem_102 (ν := ν) hr0.le n S) h_lt_hyp_1032.le)
      have h_step_hyp_55716 : wittSubspaceDef_682 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), wittSubspaceDef_682 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              sum_le_lem_168 (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := core_arithmetic_le_lem_4994 (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := core_arithmetic_le_lem_4132 (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := core_arithmetic_le_lem_4516 (ν := ν) hν hr0.le n (k + 1) W
              have h4 : wittSubspaceDef_682 ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (coeff_le_lem_102 (ν := ν) hr0.le n W) h_mem_hyp_204 _
              have core_arithmetic_eq_lem_23628 : 0 ≤ wittSubspaceDef_682 ν r (n + 1) ((X * W) ^ (k + 1)) := coeff_le_lem_102 (ν := ν) hr0.le _ _
              calc wittSubspaceDef_682 ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * wittSubspaceDef_682 ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) core_arithmetic_eq_lem_23628
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (prime_abs_sum_le_lem_4 (by positivity) h_le_hyp_9306 _) prop_fld_1538.le
          _ = 4 * M * B * r := by ring
      have core_arithmetic_exists_lem_630 : wittSubspaceDef_682 ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [core_arithmetic_eq_of_coeff_lem (ν := ν) (h_coeff_le_hyp n)]
        calc _ ≤ ν t * wittSubspaceDef_682 ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              core_arithmetic_le_lem_4994 (ν := ν) hr0.le _ _ _
          _ ≤ T * (wittSubspaceDef_682 ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                wittSubspaceDef_682 ν r (n + 1) (x * S)) :=
              mul_le_mul hT (core_arithmetic_le_lem_352 (ν := ν) hr0.le _ _ _) (coeff_le_lem_102 (ν := ν) hr0.le _ _) val_fld_2864.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add h_step_hyp_55716 hxS) val_fld_2864.le
      have zmodDef_48 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [h_step_hyp_7974, h_step_hyp_5492]; field_simp; ring
      linarith
  rw [← h_step_hyp_7974, ← h_step_hyp_23350]
  exact (key N).trans h_step_hyp_33804

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46.CoreArithmeticNs2708
