module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section


namespace AuxNs3019.AuxNs6114.WeierstrassZmodNs

open Real

theorem complex_norm_eq_lem_39 (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have aux_sym_8919 : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
    rw [Complex.sin_eq]; simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  have aux_sym_6739 : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [Complex.sin_eq]; simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
      ← Complex.ofReal_cosh]
  rw [Complex.sq_norm, Complex.normSq_apply, aux_sym_8919, aux_sym_6739]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  linear_combination (Real.sinh z.im ^ 2) * h1 + Real.sin z.re ^ 2 * h2

theorem complex_norm_le_lem_110 (z : ℂ) : ‖Complex.sin z‖ ^ 2 ≤ Real.exp (2 * |z.im|) := by
  rw [complex_norm_eq_lem_39]
  have hc : Real.cosh z.im ≤ Real.exp |z.im| := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.mpr (le_abs_self z.im)
    have := Real.exp_le_exp.mpr (neg_le_abs z.im)
    linarith
  have h2 := Real.cosh_sq z.im
  have hs := Real.sin_sq_le_one z.re
  have h0 : 0 ≤ Real.cosh z.im := (Real.cosh_pos _).le
  calc Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 ≤ Real.cosh z.im ^ 2 := by linarith
    _ ≤ Real.exp |z.im| ^ 2 := pow_le_pow_left₀ h0 hc 2
    _ = Real.exp (2 * |z.im|) := by rw [← Real.exp_nat_mul]; norm_num

theorem complex_norm_le_lem_129 (z : ℂ) : z.im ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
  rw [complex_norm_eq_lem_39]
  have : z.im ^ 2 ≤ Real.sinh z.im ^ 2 := by
    rcases le_total 0 z.im with h | h
    · have := Real.self_le_sinh_iff.mpr h
      nlinarith
    · have := Real.sinh_le_self_iff.mpr h
      have : Real.sinh z.im ≤ 0 := Real.sinh_nonpos_iff.mpr h
      nlinarith
  nlinarith [sq_nonneg (Real.sin z.re)]

theorem complex_norm_le_lem_9 {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sin z‖ ≤ 2 * ‖z‖ := by
  have h := Complex.sin_bound hz
  have h3 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
    calc ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z ^ 3 / 6‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z‖ ^ 3 / 6 := by simp [norm_pow]
  have h0 := norm_nonneg z
  have e1 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ h0 hz (n := 2)]
  have e2 : ‖z‖ ^ 5 ≤ ‖z‖ := by
    calc ‖z‖ ^ 5 = ‖z‖ * ‖z‖ ^ 4 := by ring
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 hz) h0
      _ = ‖z‖ := mul_one _
  calc ‖Complex.sin z‖ = ‖(Complex.sin z - (z - z ^ 3 / 6)) + (z - z ^ 3 / 6)‖ := by ring_nf
    _ ≤ ‖Complex.sin z - (z - z ^ 3 / 6)‖ + ‖z - z ^ 3 / 6‖ := norm_add_le _ _
    _ ≤ 2 * ‖z‖ := by linarith


noncomputable def complexFinsetProdDef_9 (σ : ℂ) (K : ℕ) (t : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(K : ℤ)) K, Complex.sin (π * (t + 1 / 2 - k * σ))

theorem complex_eq_lem_139 (σ t : ℂ) (k : ℤ) :
    ((π : ℂ) * (t + 1 / 2 - k * σ)).im = π * (t.im - k * σ.im) := by
  simp [Complex.mul_im]

theorem complex_eq_lem_271 (σ t : ℂ) :
    ((π : ℂ) * (t + 1 / 2 - ((0 : ℤ) : ℂ) * σ)).re = π * t.re + π / 2 := by
  simp [Complex.mul_re]; ring

theorem finset_card_eq_lem (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

theorem complex_deriv_lem_173 (σ : ℂ) (K : ℕ) : Differentiable ℂ (complexFinsetProdDef_9 σ K) := by
  unfold complexFinsetProdDef_9
  fun_prop

theorem eq_of_complex_lem_830 (σ : ℂ) (K : ℕ) (t : ℂ) :
    complexFinsetProdDef_9 σ K (t + 1) ^ 2 = complexFinsetProdDef_9 σ K t ^ 2 := by
  unfold complexFinsetProdDef_9
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  have : (π : ℂ) * (t + 1 + 1 / 2 - k * σ) = π * (t + 1 / 2 - k * σ) + π := by ring
  rw [this, Complex.sin_add_pi, neg_sq]

theorem eq_zero_of_complex_lem_26 (σ : ℂ) (K : ℕ) (j k : ℤ) (hk : |k| ≤ K) :
    complexFinsetProdDef_9 σ K (j - 1 / 2 + k * σ) = 0 := by
  unfold complexFinsetProdDef_9
  refine Finset.prod_eq_zero (i := k) (Finset.mem_Icc.mpr (abs_le.mp hk)) ?_
  have : (π : ℂ) * (j - 1 / 2 + k * σ + 1 / 2 - k * σ) = j * π := by ring
  rw [this, Complex.sin_int_mul_pi]

theorem complex_norm_eq_lem_20 (σ t : ℂ) (j k : ℤ) :
    ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ = ‖Complex.sin (π * (t - (j - 1 / 2 + k * σ)))‖ := by
  have : (π : ℂ) * (t + 1 / 2 - k * σ) = π * (t - (j - 1 / 2 + k * σ)) + j * π := by ring
  rw [this, Complex.sin_add, Complex.sin_int_mul_pi, mul_zero, add_zero, norm_mul]
  have h := Complex.sin_sq_add_cos_sq ((j : ℂ) * π)
  rw [Complex.sin_int_mul_pi] at h
  have h1 : ‖Complex.cos (j * π)‖ ^ 2 = 1 := by
    rw [← norm_pow]; simp at h; rcases h with h | h <;> simp [h]
  have h2 : ‖Complex.cos (j * π)‖ = 1 := by
    have := norm_nonneg (Complex.cos (j * π))
    nlinarith
  rw [h2, mul_one]

theorem complex_norm_eq_lem_25 (σ : ℂ) (K : ℕ) (t : ℂ) :
    ‖complexFinsetProdDef_9 σ K t ^ 2‖ = ∏ k ∈ Finset.Icc (-(K : ℤ)) K, ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 := by
  rw [norm_pow, complexFinsetProdDef_9, norm_prod, Finset.prod_pow]

theorem aux_le_lem_7735 (σ t : ℂ) (K : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc (-(K : ℤ)) K) :
    ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 ≤ Real.exp (2 * π * (|t.im| + K * |σ.im|)) := by
  refine (complex_norm_le_lem_110 _).trans (Real.exp_le_exp.mpr ?_)
  rw [complex_eq_lem_139]
  have hk' : |(k : ℝ)| ≤ K := by
    have := abs_le.mpr (Finset.mem_Icc.mp hk); exact_mod_cast this
  have h1 : |t.im - k * σ.im| ≤ |t.im| + K * |σ.im| := by
    calc |t.im - k * σ.im| ≤ |t.im| + |k * σ.im| := abs_sub _ _
      _ = |t.im| + |(k : ℝ)| * |σ.im| := by rw [abs_mul]
      _ ≤ |t.im| + K * |σ.im| := by gcongr
  rw [abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

theorem norm_exp_le_of_complex_lem_37 (σ t : ℂ) (K : ℕ) :
    ‖complexFinsetProdDef_9 σ K t ^ 2‖ ≤ Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
  rw [complex_norm_eq_lem_25]
  calc ∏ k ∈ Finset.Icc (-(K : ℤ)) K, ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2
      ≤ ∏ k ∈ Finset.Icc (-(K : ℤ)) K, Real.exp (2 * π * (|t.im| + K * |σ.im|)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k hk => aux_le_lem_7735 σ t K k hk)
    _ = Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
        rw [Finset.prod_const, finset_card_eq_lem, ← Real.exp_nat_mul]; push_cast; ring_nf

theorem norm_exp_le_of_complex_lem_29 (σ t : ℂ) (K : ℕ) (j k : ℤ) (hk : |k| ≤ K)
    (ht : π * ‖t - (j - 1 / 2 + k * σ)‖ ≤ 1) :
    ‖complexFinsetProdDef_9 σ K t ^ 2‖ ≤ (2 * π * ‖t - (j - 1 / 2 + k * σ)‖) ^ 2 *
      Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
  classical
  have hmem : k ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr (abs_le.mp hk)
  set B := Real.exp (2 * π * (|t.im| + K * |σ.im|))
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  rw [complex_norm_eq_lem_25, ← Finset.mul_prod_erase _ _ hmem]
  have h1 : ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 ≤ (2 * π * ‖t - (j - 1 / 2 + k * σ)‖) ^ 2 := by
    rw [complex_norm_eq_lem_20 σ t j k]
    have hn : ‖(π : ℂ) * (t - (j - 1 / 2 + k * σ))‖ = π * ‖t - (j - 1 / 2 + k * σ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have := complex_norm_le_lem_9 (hn ▸ ht)
    rw [hn] at this
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have h2 : ∏ x ∈ (Finset.Icc (-(K : ℤ)) K).erase k, ‖Complex.sin (π * (t + 1 / 2 - x * σ))‖ ^ 2 ≤
      Real.exp (2 * π * (2 * K + 1) * (|t.im| + K * |σ.im|)) := by
    calc _ ≤ ∏ x ∈ (Finset.Icc (-(K : ℤ)) K).erase k, B :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun x hx => aux_le_lem_7735 σ t K x (Finset.mem_of_mem_erase hx))
      _ = B ^ (2 * K) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hmem, finset_card_eq_lem]; rfl
      _ ≤ B ^ (2 * K + 1) := pow_le_pow_right₀ hB (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

theorem norm_le_of_complex_lem_40 (σ t : ℂ) (K : ℕ) (l : ℝ) (hl : 1 ≤ l) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (ht : ‖t‖ ≤ 1 / (8 * l)) : (1 / (8 * l)) ^ (2 * (2 * K + 1)) ≤ ‖complexFinsetProdDef_9 σ K t ^ 2‖ := by
  rw [complex_norm_eq_lem_25]
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_8919 : |t.re| ≤ 1 / (8 * l) := (Complex.abs_re_le_norm t).trans ht
  have aux_sym_6739 : |t.im| ≤ 1 / (8 * l) := (Complex.abs_im_le_norm t).trans ht
  have h_step_21241 : 1 / (8 * l) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hc : ∀ k ∈ Finset.Icc (-(K : ℤ)) K,
      (1 / (8 * l)) ^ 2 ≤ ‖Complex.sin (π * (t + 1 / 2 - k * σ))‖ ^ 2 := by
    intro k _
    rcases eq_or_ne k 0 with rfl | hk
    · rw [complex_norm_eq_lem_39, complex_eq_lem_271, Real.sin_add_pi_div_two]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := π * t.re)
      have hp := Real.pi_lt_four
      have hp0 := Real.pi_pos
      have hx : |π * t.re| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hp0]
        nlinarith [abs_nonneg t.re]
      have hx2 : (π * t.re) ^ 2 ≤ 1 / 4 := by
        have := sq_abs (π * t.re)
        nlinarith [abs_nonneg (π * t.re)]
      have h_step_36220 : 0 ≤ 1 / (8 * l) := by positivity
      nlinarith [sq_nonneg (Real.sinh ((π : ℂ) * (t + 1 / 2 - ((0 : ℤ) : ℂ) * σ)).im)]
    · have aux_sym_6640 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : 1 ≤ |k| := Int.one_le_abs hk
        exact_mod_cast this
      have aux_sym_8976 : 3 / (8 * l) ≤ |t.im - k * σ.im| := by
        have e1 : |(k : ℝ) * σ.im| ≤ |t.im - k * σ.im| + |t.im| := by
          have := abs_sub (t.im) (t.im - k * σ.im)
          simp only [sub_sub_cancel] at this
          linarith [abs_sub_comm (t.im - k * σ.im) t.im, this]
        have e2 : 1 / (2 * l) ≤ |(k : ℝ) * σ.im| := by
          rw [abs_mul]; nlinarith [abs_nonneg σ.im]
        have aux_sym_7858 : 3 / (8 * l) = 1 / (2 * l) - 1 / (8 * l) := by field_simp; norm_num
        linarith
      have hs := complex_norm_le_lem_129 (π * (t + 1 / 2 - k * σ))
      rw [complex_eq_lem_139] at hs
      have hsq : (3 / (8 * l)) ^ 2 ≤ (t.im - k * σ.im) ^ 2 := by
        have := sq_abs (t.im - k * σ.im)
        nlinarith [div_pos (by norm_num : (0:ℝ) < 3) (by positivity : (0:ℝ) < 8 * l)]
      have hp := Real.pi_gt_three
      have aux_sym_755 : (1 / (8 * l)) ^ 2 ≤ (π * (t.im - k * σ.im)) ^ 2 := by
        rw [mul_pow]
        have : (1 / (8 * l)) ^ 2 ≤ (3 / (8 * l)) ^ 2 := by
          gcongr; norm_num
        have h_step_256 : (1 : ℝ) ≤ π ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_right h_step_256 (sq_nonneg (t.im - k * σ.im))
        linarith
      linarith
  calc (1 / (8 * l)) ^ (2 * (2 * K + 1)) = ∏ k ∈ Finset.Icc (-(K : ℤ)) K, (1 / (8 * l)) ^ 2 := by
        rw [Finset.prod_const, finset_card_eq_lem, ← pow_mul]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) hc



open Real Filter Topology

theorem le_of_norm_lem_24 (Λ : PeriodPair) (l : ℝ) (h_step_23599 : AuxStruct253 Λ) (hl : 1 ≤ l)
    (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) :
    1 / (2 * l) ≤ |(Λ.ω₂ / Λ.ω₁).im| ∧ 1 / (2 * l) ≤ |(Λ.ω₁ / Λ.ω₂).im| := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have hn : 1 ≤ ‖Λ.ω₂ / Λ.ω₁‖ := by
    rw [norm_div, one_le_div (norm_pos_iff.mpr h1)]; exact h_step_23599.1
  set τ := Λ.ω₂ / Λ.ω₁
  have hx : |τ.re| ≤ 1 / 2 := h_step_23599.2
  have hsq : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hx2 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_abs τ.re; nlinarith [abs_nonneg τ.re]
  have hy2 : 3 / 4 ≤ τ.im ^ 2 := by nlinarith
  have hy : 1 / 2 ≤ |τ.im| := by
    have := sq_abs τ.im; nlinarith [abs_nonneg τ.im]
  have aux_sym_4173 : |τ.im| ≤ l := (Complex.abs_im_le_norm τ).trans hτ
  have aux_sym_7560 : 1 / (2 * l) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨aux_sym_7560.trans hy, ?_⟩
  have hinv : Λ.ω₁ / Λ.ω₂ = τ⁻¹ := by rw [inv_div]
  rw [hinv, Complex.inv_im, Complex.normSq_apply, abs_div, abs_neg]
  have hpos : 0 < τ.re * τ.re + τ.im * τ.im := by nlinarith
  rw [abs_of_pos hpos, div_le_div_iff₀ (by positivity) hpos]
  have := sq_abs τ.im
  nlinarith [abs_nonneg τ.im]

theorem complex_eq_of_zmod_lem_4 (p : ℕ) (Λ : PeriodPair) (ω σ : ℂ) (a : Fin 2 → ZMod p) (hp : Odd p)
    (h_step_38043 : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (w : ℂ) (hw : w ∈ Λ.lattice) :
    ∃ j k : ℤ, ∀ t : ℂ,
      ω / 2 + t * ω / p + aux_sym_728 Λ a - w = ω / p * (t - (j - 1 / 2 + k * σ)) := by
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h2 : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hw
  have hp0 : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := by norm_cast
  unfold aux_sym_728
  rcases h_step_38043 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨(2 * r + 1) * m - r - (a 0).val, (2 * r + 1) * n - (a 1).val, fun t => ?_⟩
    field_simp
    push_cast
    ring
  · refine ⟨(2 * r + 1) * n - r - (a 1).val, (2 * r + 1) * m - (a 0).val, fun t => ?_⟩
    field_simp
    push_cast
    ring

theorem complex_eq_lem_420 (σ : ℂ) (j k : ℤ) : ((j : ℂ) - 1 / 2 + k * σ).im = k * σ.im := by
  simp

theorem complex_norm_le_lem_120 (σ : ℂ) (l : ℝ) (hl : 1 ≤ l) (hσ : 1 / (2 * l) ≤ |σ.im|) (j k j' k' : ℤ)
    (aux_sym_8036 : ¬ (j = j' ∧ k = k')) :
    1 / (2 * l) ≤ ‖((j : ℂ) - 1 / 2 + k * σ) - (j' - 1 / 2 + k' * σ)‖ := by
  have aux_sym_7560 : 1 / (2 * l) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  by_cases hk : k = k'
  · subst hk
    have hj : j ≠ j' := fun h => aux_sym_8036 ⟨h, rfl⟩
    have : ((j : ℂ) - 1 / 2 + k * σ) - (j' - 1 / 2 + k * σ) = ((j - j' : ℤ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_intCast]
    have : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hj)
    linarith
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, complex_eq_lem_420, complex_eq_lem_420, ← sub_mul, abs_mul]
    have : (1 : ℝ) ≤ |((k : ℝ) - k')| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    nlinarith [abs_nonneg σ.im]

theorem le_of_complex_lem_73 (σ : ℂ) (Y : ℝ) (k : ℤ) (hσ : 0 < |σ.im|) (h : |(k : ℝ)| * |σ.im| ≤ Y + 2) :
    |k| ≤ (⌊(Y + 2) / |σ.im|⌋₊ : ℕ) := by
  have h1 : ((k.natAbs : ℕ) : ℝ) ≤ (Y + 2) / |σ.im| := by
    rw [le_div_iff₀ hσ, Nat.cast_natAbs, Int.cast_abs]; exact h
  have h2 : k.natAbs ≤ ⌊(Y + 2) / |σ.im|⌋₊ := Nat.le_floor h1
  rw [Int.abs_eq_natAbs]; exact_mod_cast h2

open scoped Classical in
noncomputable def weierstrassComplexNhdsDef (Λ : PeriodPair) (c β : ℂ) (h : ℂ → ℂ) (u : ℂ) : ℂ :=
  if c * u + β ∈ Λ.lattice then limUnder (𝓝[≠] u) (fun v => h v * Λ.weierstrassP (c * v + β))
  else h u * Λ.weierstrassP (c * u + β)

theorem eventually_lem_23 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (t₀ : ℂ) :
    ∀ᶠ u in 𝓝[≠] t₀, c * u + β ∉ Λ.lattice := by
  have hcont : Continuous fun u : ℂ => c * u + β := by fun_prop
  have h1 : (fun u : ℂ => c * u + β) ⁻¹' (Λ.lattice \ {c * t₀ + β} : Set ℂ)ᶜ ∈ 𝓝 t₀ :=
    hcont.continuousAt.preimage_mem_nhds (Λ.compl_lattice_sdiff_singleton_mem_nhds _)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u hu aux_sym_8036 hmem
  apply hu
  refine ⟨hmem, fun heq => aux_sym_8036 ?_⟩
  have : c * u = c * t₀ := by simpa using heq
  exact mul_left_cancel₀ hc this

theorem complex_analytic_of_deriv_lem_2 (Λ : PeriodPair) (c β : ℂ) (h : ℂ → ℂ)
    (hh : Differentiable ℂ h) (t₀ : ℂ) (ht : c * t₀ + β ∉ Λ.lattice) :
    AnalyticAt ℂ (weierstrassComplexNhdsDef Λ c β h) t₀ := by
  have hcont : Continuous fun u : ℂ => c * u + β := by fun_prop
  have hopen : IsOpen ((fun u : ℂ => c * u + β) ⁻¹' (Λ.lattice : Set ℂ)ᶜ) :=
    Λ.isClosed_lattice.isOpen_compl.preimage hcont
  have hP : AnalyticAt ℂ (fun u => Λ.weierstrassP (c * u + β)) t₀ :=
    (Λ.analyticOnNhd_weierstrassP _ ht).comp (f := fun u => c * u + β) (by fun_prop)
  have hF : AnalyticAt ℂ (fun u => h u * Λ.weierstrassP (c * u + β)) t₀ :=
    (hh.analyticAt t₀).mul hP
  refine hF.congr ?_
  filter_upwards [hopen.mem_nhds ht] with u hu
  simp only [weierstrassComplexNhdsDef, ite_eq_right (show c * u + β ∉ Λ.lattice from hu)]

theorem complex_analytic_of_deriv_lem_12 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (P : ℂ → ℂ)
    (hP : Differentiable ℂ P) (t₀ : ℂ) (hP₀ : P t₀ = 0) (ht : c * t₀ + β ∈ Λ.lattice) :
    AnalyticAt ℂ (weierstrassComplexNhdsDef Λ c β fun u => P u ^ 2) t₀ := by
  set w := c * t₀ + β with hw
  set D := dslope P t₀
  have h_step_49761 : ∀ u, P u = (u - t₀) * D u := by
    intro u
    have := sub_smul_dslope P t₀ u
    rw [hP₀, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hD : Differentiable ℂ D :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP.differentiableOn)
  set H : ℂ → ℂ := fun u =>
    P u ^ 2 * (Λ.weierstrassPExcept w (c * u + β) - 1 / w ^ 2) + D u ^ 2 / c ^ 2
  have hE : AnalyticAt ℂ (fun u => Λ.weierstrassPExcept w (c * u + β)) t₀ :=
    (Λ.analyticAt_weierstrassPExcept w).comp (f := fun u => c * u + β) (by fun_prop)
  have hH : AnalyticAt ℂ H t₀ :=
    (((hP.analyticAt t₀).pow 2).mul (hE.sub analyticAt_const)).add
      (((hD.analyticAt t₀).pow 2).div analyticAt_const (pow_ne_zero 2 hc))
  have hFH : ∀ u, u ≠ t₀ → P u ^ 2 * Λ.weierstrassP (c * u + β) = H u := by
    intro u hu
    have hsub : u - t₀ ≠ 0 := sub_ne_zero.mpr hu
    have he := Λ.weierstrassPExcept_add ⟨w, ht⟩ (c * u + β)
    simp only at he
    rw [← he, h_step_49761 u]
    have : c * u + β - w = c * (u - t₀) := by rw [hw]; ring
    simp only [H, h_step_49761 u, this]
    field_simp
    ring
  have hT : Tendsto (fun u => P u ^ 2 * Λ.weierstrassP (c * u + β)) (𝓝[≠] t₀) (𝓝 (H t₀)) := by
    refine (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hFH u hu).symm
  have hG₀ : weierstrassComplexNhdsDef Λ c β (fun u => P u ^ 2) t₀ = H t₀ := by
    rw [weierstrassComplexNhdsDef, ite_eq_left ht]; exact hT.limUnder_eq
  refine hH.congr ?_
  have aux_sym_398 := eventually_nhdsWithin_iff.mp (eventually_lem_23 Λ c β hc t₀)
  filter_upwards [aux_sym_398] with u hu
  by_cases hut : u = t₀
  · rw [hut, hG₀]
  · rw [weierstrassComplexNhdsDef, ite_eq_right (hu hut)]; exact (hFH u hut).symm

theorem norm_le_of_weierstrass_complex_lem_6 (Λ : PeriodPair) (c β : ℂ) (hc : c ≠ 0) (h : ℂ → ℂ) (t₀ : ℂ)
    (hA : AnalyticAt ℂ (weierstrassComplexNhdsDef Λ c β h) t₀) (M : ℝ)
    (hM : ∀ᶠ u in 𝓝[≠] t₀, c * u + β ∉ Λ.lattice → ‖h u * Λ.weierstrassP (c * u + β)‖ ≤ M) :
    ‖weierstrassComplexNhdsDef Λ c β h t₀‖ ≤ M := by
  have aux_sym_398 : ∀ᶠ u in 𝓝[≠] t₀, ‖weierstrassComplexNhdsDef Λ c β h u‖ ≤ M := by
    filter_upwards [eventually_lem_23 Λ c β hc t₀, hM] with u hu h_step_19339
    rw [weierstrassComplexNhdsDef, ite_eq_right hu]; exact h_step_19339 hu
  exact le_of_tendsto (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm aux_sym_398

end AuxNs3019.AuxNs6114.WeierstrassZmodNs
