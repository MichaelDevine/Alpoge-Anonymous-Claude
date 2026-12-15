module

public import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic1300

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open Finset

private lemma abs_lt_lem_338 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma core_arithmetic_le_lem_6156 (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have h_dvd_hyp_98 : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, h_dvd_hyp_98]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma core_arithmetic_le_lem_4012 {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma core_arithmetic_le_lem_2914 {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((core_arithmetic_le_lem_6156 _).trans (core_arithmetic_le_lem_4012 le_rfl))

private lemma core_arithmetic_le_lem_2174 {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (abs_lt_lem_338 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma core_arithmetic_le_lem_1558 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  core_arithmetic_le_lem_2914 ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (abs_lt_lem_338 _).le

private lemma core_arithmetic_le_lem_3928 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  core_arithmetic_le_lem_2914 ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (abs_lt_lem_338 _).le

private lemma core_arithmetic_le_lem_5500 {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  core_arithmetic_le_lem_2914 ha hb h₁ h₂ fun _ ha hb => core_arithmetic_le_lem_2174 ha hb

private lemma core_arithmetic_le_lem_3858 {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  core_arithmetic_le_lem_2914 ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (core_arithmetic_le_lem_2174 ha ha)

private lemma core_arithmetic_le_lem_3086 {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (core_arithmetic_le_lem_4012 (hu.trans (ack_mono_right 27 (by omega)))))

private lemma core_arithmetic_le_lem_1994 {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma core_arithmetic_le_lem_4526 {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma abs_le_lem_126 (D d : ℕ) :
    |logDef_76 D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold logDef_76
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma core_arithmetic_le_lem_2714 {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈logSqrtDef_8 N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have h_step_hyp_56554 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_ne_zero_hyp_1368 : (0 : ℝ) < A := by linarith
  have polynomial_rings_eq_lem_496 : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ h_ne_zero_hyp_1368]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one h_ne_zero_hyp_1368]; exact h_step_hyp_56554
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt polynomial_rings_eq_lem_496.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have h_log_le_hyp_966 : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have h_log_le_hyp_1004 : Real.log A ≤ K :=
    (Real.log_le_self h_ne_zero_hyp_1368.le).trans (by exact_mod_cast hA)
  have h_log_le_hyp_632 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold logSqrtDef_8
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem core_arithmetic_eq_lem_16244 : IsCoreArithmeticLePred474 := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr h_le_hyp_14996 h_le_hyp_1272 h_le_hyp_8898 h_le_hyp_11996 h_le_hyp_9428 bN abs_le_lem_890 matrix_det_ne_zero_of_lin_indep_lem_4 g n d
  unfold coreArithmeticDef_2796 at h_le_hyp_14996 h_le_hyp_1272 h_le_hyp_8898 h_le_hyp_11996 h_le_hyp_9428 bN abs_le_lem_890 matrix_det_ne_zero_of_lin_indep_lem_4
  dsimp only [artinGaloisDef_528]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := artinGaloisDef_1314 M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈logSqrtDef_8 N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have h_le_hyp_2808 : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((h_le_hyp_1272 g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (core_arithmetic_le_lem_2714 ((bN g M).trans (ack_le_ack hr le_rfl))
            ((abs_le_lem_890 g M).trans (ack_le_ack hr le_rfl)) (matrix_det_ne_zero_of_lin_indep_lem_4 g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ h_le_hyp_2808)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_eq_hyp_6764 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logDef_76 D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈logSqrtDef_8 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |logDef_76 D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (abs_le_lem_126 D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈logSqrtDef_8 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (h_eq_hyp_6764.trans (Nat.cast_le.mpr (core_arithmetic_le_lem_4526 (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have hn : n ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have hd : d ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have h_dvd_hyp_98 : 8 ≤ ack 27 (x + 0) := core_arithmetic_le_lem_1994 (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    core_arithmetic_le_lem_3086 hr (h_le_hyp_14996 g n) (core_arithmetic_le_lem_1994 (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    core_arithmetic_le_lem_3086 hr (h_le_hyp_8898 g) (core_arithmetic_le_lem_1994 (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    core_arithmetic_le_lem_3086 hr (h_le_hyp_11996 g) (core_arithmetic_le_lem_1994 (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    core_arithmetic_le_lem_3086 hr (h_le_hyp_9428 g) (core_arithmetic_le_lem_1994 (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    core_arithmetic_le_lem_3928 (core_arithmetic_le_lem_3928 hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have h_eq_hyp_7050 : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    core_arithmetic_le_lem_3928 hP hP (by norm_num) (by norm_num)
  have h_step_hyp_8892 : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    core_arithmetic_le_lem_3928 hM₁ h_eq_hyp_7050 (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := core_arithmetic_le_lem_3928 h_dvd_hyp_98 h_step_hyp_8892 (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := core_arithmetic_le_lem_5500 hMb h2 (by norm_num) (by norm_num)
  have h_dvd_hyp_118 : 4 * M ^ 2 ≤ ack 27 (x + 8) := core_arithmetic_le_lem_3928 h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := core_arithmetic_le_lem_3928 h2 hg (by norm_num) (by norm_num)
  have h_eq_hyp_6708 : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    core_arithmetic_le_lem_5500 h_dvd_hyp_118 h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    core_arithmetic_le_lem_3858 h_eq_hyp_6708 (by norm_num)
  have h_dvd_hyp_248 : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := core_arithmetic_le_lem_3928 hd h_dvd_hyp_118 (by norm_num) (by norm_num)
  have mvpoly_poly_tot_deg_le_lem_206 : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    core_arithmetic_le_lem_3928 hfac h_dvd_hyp_248 (by norm_num) (by norm_num)
  have h_step_hyp_52604 : D ≤ ack 27 (x + 12) := by
    rw [hD, artinGaloisDef_1314]
    exact core_arithmetic_le_lem_1558 mvpoly_poly_tot_deg_le_lem_206 h_dvd_hyp_118 (by norm_num) (by norm_num)
  have h_le_hyp_4568 : D * d ≤ ack 27 (x + 13) := core_arithmetic_le_lem_3928 h_step_hyp_52604 hd (by norm_num) (by norm_num)
  have h_le_hyp_15442 : g + M ≤ ack 27 (x + 7) := core_arithmetic_le_lem_1558 hg hMb (by norm_num) (by norm_num)
  have h_le_hyp_1712 : g + M + 5 ≤ ack 27 (x + 8) := core_arithmetic_le_lem_1558 h_le_hyp_15442 h5 (by norm_num) (by norm_num)
  have h_le_hyp_9416 : K ≤ ack 27 (x + 9) := core_arithmetic_le_lem_3086 le_rfl le_rfl h_le_hyp_1712 (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := core_arithmetic_le_lem_3858 h_le_hyp_9416 (by norm_num)
  have h_le_hyp_3072 : 4 * g ≤ ack 27 (x + 1) := core_arithmetic_le_lem_3928 h4 hg (by norm_num) (by norm_num)
  have h_eq_hyp_3408 : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    core_arithmetic_le_lem_5500 hKf h_le_hyp_3072 (by norm_num) (by norm_num)
  have h_subset_hyp_216 : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    core_arithmetic_le_lem_3928 h_le_hyp_9416 h_eq_hyp_3408 (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    core_arithmetic_le_lem_1558 h_subset_hyp_216 h_le_hyp_9416 (by norm_num) (by norm_num)
  have h_step_hyp_30864 : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    core_arithmetic_le_lem_3928 h_le_hyp_4568 hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := core_arithmetic_le_lem_1558 hg hn (by norm_num) (by norm_num)
  have h_le_hyp_13464 : g + n + M ≤ ack 27 (x + 7) := core_arithmetic_le_lem_1558 hgn hMb (by norm_num) (by norm_num)
  have h_le_hyp_12650 : g + n + M + D * d ≤ ack 27 (x + 14) :=
    core_arithmetic_le_lem_1558 h_le_hyp_13464 h_le_hyp_4568 (by norm_num) (by norm_num)
  have h_le_hyp_5218 : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    core_arithmetic_le_lem_1558 h_le_hyp_12650 h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := core_arithmetic_le_lem_3086 le_rfl le_rfl h_le_hyp_5218 (by norm_num)
  have h_abs_hyp_36 : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    core_arithmetic_le_lem_1558 hQb h_step_hyp_30864 (by norm_num) (by norm_num)
  have h_le_hyp_1306 : D * d + 1 ≤ ack 27 (x + 14) := core_arithmetic_le_lem_1558 h_le_hyp_4568 h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    core_arithmetic_le_lem_3928 h_le_hyp_1306 h_abs_hyp_36 (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := core_arithmetic_le_lem_3858 h_step_hyp_52604 (by norm_num)
  have h_le_hyp_12502 : D + D.factorial ≤ ack 27 (x + 14) := core_arithmetic_le_lem_1558 h_step_hyp_52604 hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    core_arithmetic_le_lem_3928 h_le_hyp_4568 h_le_hyp_12502 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := core_arithmetic_le_lem_1558 hg h1 (by norm_num) (by norm_num)
  have h_le_hyp_5326 : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    core_arithmetic_le_lem_3928 hg1 hdisc (by norm_num) (by norm_num)
  exact core_arithmetic_le_lem_1558 h_le_hyp_5326 hS (by norm_num) (by norm_num)

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
