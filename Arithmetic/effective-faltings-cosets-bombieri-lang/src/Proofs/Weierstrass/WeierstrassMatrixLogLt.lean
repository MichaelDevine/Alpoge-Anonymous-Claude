module
public import Proofs.Polynomial.PolyPrimeLog3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real WeierstrassCurve

private theorem aux_lt_lem_733 (A B : ℤ) : 0 < logDef_64 A B :=
  Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_right _ _))

private theorem aux_eq_lem_10793 {A B : ℤ} {x y : ℚ}
    (h : (weierstrassDef_71 A B).toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 + A * x + B := by
  have h1 := (Affine.equation_iff x y).mp h.1
  simpa [weierstrassDef_71] using h1

private theorem aux_sym_2721 {A B : ℤ} {P : auxDef_2138 A B}
    (hP : ¬ IsOfFinAddOrder P) {k : ℕ} (hk : 0 < k) : k • P ≠ 0 := fun h =>
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, h⟩)

private theorem aux_ne_zero_lem_209 {A B : ℤ} {Q : auxDef_2138 A B} (hQ : Q ≠ 0) : auxDef_1567 Q ≠ 0 := by
  cases Q with
  | zero => exact (hQ Affine.Point.zero_def).elim
  | some x y h => exact x.den_pos.ne'

private theorem log_le_lem_39 {A B : ℤ} (Q : auxDef_2138 A B) :
    Real.log (auxDef_1567 Q) ≤ Q.naiveHeight := by
  cases Q with
  | zero => simp [auxDef_1567, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep]
  | some x y h =>
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Rat.logHeight₁_eq_log_max]
    simp only [auxDef_1567, Matrix.cons_val_zero]
    exact Real.log_le_log (by exact_mod_cast x.den_pos) (by exact_mod_cast le_max_right _ _)

private theorem aux_eq_lem_7916 (hQ : auxDef_1755) {A B : ℤ} (hd : aux_sym_2112 A B ≠ 0)
    (P : auxDef_2138 A B) (k : ℕ) : filterDef_7 (k • P) = (k : ℝ) ^ 2 * filterDef_7 P := by
  have h := hQ A B hd P k
  rwa [natCast_zsmul, Int.cast_natCast] at h

private theorem log_le_lem_230 {C₂ : ℝ}
    (hC₂ : ∀ A B : ℤ, aux_sym_2112 A B ≠ 0 → ∀ x y : ℚ, y ≠ 0 → y ^ 2 = x ^ 3 + A * x + B →
      (1 / 2 - 1 / 16) * Height.logHeight₁ x ≤ Real.log (aux_sym_9553 x.den) + C₂ * logDef_64 A B)
    {A B : ℤ} (hd : aux_sym_2112 A B ≠ 0) {Q : auxDef_2138 A B} (hQ : 2 • Q ≠ 0) :
    7 / 16 * Q.naiveHeight ≤ Real.log (aux_sym_9553 (auxDef_1567 Q)) + C₂ * logDef_64 A B := by
  cases Q with
  | zero => exact (hQ (by rw [Affine.Point.zero_def]; exact smul_zero _)).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply hQ
      have hneg : -(Affine.Point.some _ _ h) = Affine.Point.some _ _ h := by
        rw [Affine.Point.neg_some]
        simp [Affine.negY, weierstrassDef_71]
      rw [two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    have hb := hC₂ A B hd x y hy (aux_eq_lem_10793 h)
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp only [auxDef_1567, Matrix.cons_val_zero]
    linarith

private theorem log_sum_le_of_finset_lem_25 {D : ℕ} {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ l ∈ s, f l ≠ 0)
    (h : aux_sym_9553 D ^ 2 ∣ ∏ l ∈ s, f l) :
    2 * Real.log (aux_sym_9553 D) ≤ ∑ l ∈ s, Real.log (f l) := by
  have aux_sym_8200 : ∏ l ∈ s, f l ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_8200) h
  have h_step_3470 : 0 < aux_sym_9553 D := by
    unfold aux_sym_9553
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h_step_17129 : (0 : ℝ) < aux_sym_9553 D := by exact_mod_cast h_step_3470
  calc 2 * Real.log (aux_sym_9553 D) = Real.log ((aux_sym_9553 D : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
    _ ≤ Real.log (∏ l ∈ s, (f l : ℝ)) :=
        Real.log_le_log (pow_pos h_step_17129 2) (by exact_mod_cast hle)
    _ = ∑ l ∈ s, Real.log (f l) :=
        Real.log_prod (fun l hl => by exact_mod_cast hf l hl)

private theorem aux_le_lem_4291 {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ n := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

private theorem aux_le_lem_9613 {c C₁ C₂ J h x H R k S : ℝ} (hc : 0 < c) (aux_sym_5952 : 0 < J)
    (hx : 1 ≤ x) (h_step_15598 : c * J ≤ h) (hS : S ≤ 3 / 4) (hk : k ≤ x) (aux_sym_6142 : 0 ≤ k)
    (hL : 7 / 16 * H ≤ R + C₂ * J) (hH : x ^ 2 * h - C₁ * J ≤ H)
    (hU : 2 * R ≤ x ^ 2 * h * S + k * (C₁ * J)) :
    x ^ 2 ≤ (8 / c * (2 * |C₁| + 2 * |C₂|) + 1) * (1 + x) := by
  have hh : 0 ≤ h := (mul_pos hc aux_sym_5952).le.trans h_step_15598
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 * h * S ≤ x ^ 2 * h * (3 / 4) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hx2 hh)
  have h_step_1095 : C₁ * J ≤ |C₁| * J := mul_le_mul_of_nonneg_right (le_abs_self C₁) aux_sym_5952.le
  have h_step_24306 : C₂ * J ≤ |C₂| * J := mul_le_mul_of_nonneg_right (le_abs_self C₂) aux_sym_5952.le
  have h_step_33084 : -(C₁ * J) ≤ |C₁| * J := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs C₁) aux_sym_5952.le
    linarith
  have h2 : k * (C₁ * J) ≤ x * (|C₁| * J) :=
    (mul_le_mul_of_nonneg_left h_step_1095 aux_sym_6142).trans
      (mul_le_mul_of_nonneg_right hk (mul_nonneg (abs_nonneg _) aux_sym_5952.le))
  have h3 : x ^ 2 * (c * J) ≤ x ^ 2 * h := mul_le_mul_of_nonneg_left h_step_15598 hx2
  have h4 : x ^ 2 * c * J ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) * J := by nlinarith
  have h5 : x ^ 2 * c ≤ 8 * (|C₁| * x + |C₁| + 2 * |C₂|) := le_of_mul_le_mul_right h4 aux_sym_5952
  have aux_sym_10106 : x ^ 2 ≤ 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h7 : |C₁| * x + |C₁| + 2 * |C₂| ≤ (2 * |C₁| + 2 * |C₂|) * (1 + x) := by
    nlinarith [abs_nonneg C₁, abs_nonneg C₂]
  have h_step_21241 : 8 / c * (|C₁| * x + |C₁| + 2 * |C₂|) ≤ 8 / c * ((2 * |C₁| + 2 * |C₂|) * (1 + x)) :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  nlinarith

private theorem aux_le_lem_5590 {K x : ℝ} (hx : 1 ≤ x) (h : x ^ 2 ≤ K * (1 + x)) :
    x ≤ 2 * K := by
  have hK : 0 < K := by nlinarith
  have h1 : K * (1 + x) ≤ K * (2 * x) := mul_le_mul_of_nonneg_left (by linarith) hK.le
  nlinarith

private theorem aux_lem_7933 (D E : ℕ) :
    8 / (1 / (D : ℝ)) * (2 * |(auxDef_349 : ℝ)| + 2 * |(E : ℝ) + 2|) + 1 =
      ((8 * D * (2 * E + 20) + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
  simp only [auxDef_349, div_div_eq_mul_div, div_one]
  push_cast
  ring

theorem aux_lem_29359 : auxDef_11516 := by
  intro D E hH hC₁ hC₂ h_step_19627 h_step_4434 h_step_35765
  obtain ⟨hc, h_step_26078⟩ := h_step_35765
  intro A B hd hr P hP n hn
  have hn2 : 2 ≤ n := by
    have h := hn
    generalize 8 * D * (2 * E + 20) + 1 = X at h
    omega
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have aux_sym_2075 := h_step_19627 A B hd P hP n hn2 aux_sym_8036
  have aux_sym_5952 := aux_lt_lem_733 A B
  have hx1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2n : 2 • (n • P) ≠ 0 := by
    rw [smul_smul]
    exact aux_sym_2721 hP (by omega)
  have hL := log_le_lem_230 hC₂ hd h2n
  have h_step_38948 : (n : ℝ) ^ 2 * filterDef_7 P - (auxDef_349 : ℝ) * logDef_64 A B ≤
      (n • P).naiveHeight := by
    have := (abs_le.mp (hC₁ A B hd (n • P))).2
    rw [aux_eq_lem_7916 hH.2.1 hd] at this
    linarith
  have hnz : ∀ l ∈ n.primeFactors, auxDef_1567 ((n / l) • P) ≠ 0 := fun l hl =>
    aux_ne_zero_lem_209 (aux_sym_2721 hP
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hl))
        (Nat.prime_of_mem_primeFactors hl).pos))
  have aux_sym_8118 := log_sum_le_of_finset_lem_25 hnz aux_sym_2075
  have aux_sym_3777 : ∑ l ∈ n.primeFactors, Real.log (auxDef_1567 ((n / l) • P)) ≤
      ∑ l ∈ n.primeFactors, ((n : ℝ) ^ 2 * filterDef_7 P * (1 / (l : ℝ) ^ 2) +
        (auxDef_349 : ℝ) * logDef_64 A B) := by
    apply Finset.sum_le_sum
    intro l hl
    have hl' := Nat.prime_of_mem_primeFactors hl
    have hdvd := Nat.dvd_of_mem_primeFactors hl
    have aux_sym_10764 := (abs_le.mp (hC₁ A B hd ((n / l) • P))).1
    rw [aux_eq_lem_7916 hH.2.1 hd, Nat.cast_div hdvd (by exact_mod_cast hl'.ne_zero)] at aux_sym_10764
    have aux_sym_5417 := log_le_lem_39 ((n / l) • P)
    have h_step_17229 : (l : ℝ) ≠ 0 := by exact_mod_cast hl'.ne_zero
    have heq : ((n : ℝ) / l) ^ 2 * filterDef_7 P =
        (n : ℝ) ^ 2 * filterDef_7 P * (1 / (l : ℝ) ^ 2) := by
      field_simp
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at aux_sym_3777
  obtain ⟨hS, hcard⟩ := h_step_4434 n (by omega)
  have h_step_11383 : (n.primeFactors.card : ℝ) ≤ n := hcard.trans (aux_le_lem_4291 (by omega))
  have hbound := aux_le_lem_9613 hc aux_sym_5952 hx1 (h_step_26078 A B hd hr P hP) hS h_step_11383
    (Nat.cast_nonneg _) hL h_step_38948 (aux_sym_8118.trans aux_sym_3777)
  have hle := aux_le_lem_5590 hx1 hbound
  rw [aux_lem_7933] at hle
  have hnR : ((2 * (8 * D * (2 * E + 20) + 1) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hle hnR
  linarith

end AuxNs3019
