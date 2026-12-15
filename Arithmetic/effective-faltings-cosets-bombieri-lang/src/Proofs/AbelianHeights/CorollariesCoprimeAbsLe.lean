module
public import Proofs.AbelianHeights.CorollariesCoprimeSeparableCoeff

@[expose] public section

namespace Corollaries

open AbcStatement Polynomial

private lemma coprime_abs_le_lem_2 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    naturalRadical (m * n) ≤ naturalRadical m * naturalRadical n := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

private lemma abelian_heights_ne_zero_lem_22 (n : ℕ) : naturalRadical (n ^ 2) = naturalRadical n := by
  unfold naturalRadical
  rw [Nat.primeFactors_pow n two_ne_zero]

private lemma combinatorics_graph_le_lem_2510 {n : ℕ} (hn : n ≠ 0) : naturalRadical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

private lemma exp_le_lem_430 (n : ℕ) : 1 ≤ naturalRadical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma nat_deg_eq_lem_112 (A B : ℤ) : (X ^ 3 + C A * X + C B : ℤ[X]).natDegree = 3 := by
  compute_degree!

private lemma coeff_abs_le_lem_62 {A B : ℤ} {H : ℝ} (hA : |(A : ℝ)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hH : 1 ≤ H) (i : ℕ) :
    |((X ^ 3 + C A * X + C B : ℤ[X]).coeff i : ℝ)| ≤ H := by
  have hc : (X ^ 3 + C A * X + C B : ℤ[X]).coeff i =
      if i = 3 then 1 else if i = 1 then A else if i = 0 then B else 0 := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  rw [hc]
  split_ifs <;> (try simp only [Int.cast_one, Int.cast_zero, abs_one, abs_zero]) <;> linarith

private lemma abelian_heights_eq_lem_772 (A B a d : ℤ) :
    coeffNatDegSumDef_18 (X ^ 3 + C A * X + C B) a d = a ^ 3 + A * a * d ^ 2 + B * d ^ 3 := by
  rw [coeffNatDegSumDef_18, nat_deg_eq_lem_112]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  norm_num
  ring

private lemma separable_prop_lem_4 {A B : ℤ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ((X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
  have hD : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by exact_mod_cast h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Int.coe_castRingHom]
  set p : ℚ := (A : ℚ)
  set q : ℚ := (B : ℚ)
  have diff_deriv_eq_lem_12 : derivative (X ^ 3 + C p * X + C q) = 3 * X ^ 2 + C p := by
    simp only [derivative_X_pow_succ, Nat.cast_ofNat, map_add, map_one,
      derivative_mul, derivative_C, zero_mul, derivative_X, mul_one, zero_add, add_zero,
      add_left_inj, mul_eq_mul_right_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, X_ne_zero, or_false]
    rw [show (C 2 : ℚ[X]) = 2 from map_ofNat C 2]
    norm_num
  have key : (27 * C q - 18 * C p * X) * (X ^ 3 + C p * X + C q) +
      (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2) * (3 * X ^ 2 + C p) =
        C (4 * p ^ 3 + 27 * q ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * (27 * C q - 18 * C p * X),
    C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2), ?_⟩
  rw [diff_deriv_eq_lem_12]
  calc _ = C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * ((27 * C q - 18 * C p * X) * (X ^ 3 + C p * X + C q) +
        (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2) * (3 * X ^ 2 + C p)) := by ring
    _ = 1 := by rw [key, ← C_mul, inv_mul_cancel₀ hD, C_1]

private lemma abelian_heights_le_of_abs_lem_8 {a A B w d M H : ℝ}
    (hw : w ^ 2 = a ^ 3 + A * a * d ^ 2 + B * d ^ 3) (ha : |a| ≤ M) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ M)
    (hA : |A| ≤ H) (hB : |B| ≤ H) (hH : 1 ≤ H) :
    w ^ 2 ≤ 3 * H * M ^ 3 := by
  have prop_fld_1538 : 0 ≤ M := core_arithmetic_exists_lem_828.trans hd
  have t1 : |a ^ 3| ≤ M ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 3
  have t2 : |A * a * d ^ 2| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg core_arithmetic_exists_lem_828]
    calc |A| * |a| * d ^ 2 ≤ H * M * M ^ 2 :=
          mul_le_mul (mul_le_mul hA ha (abs_nonneg _) (by linarith [abs_nonneg A]))
            (pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2) (by positivity) (by positivity)
      _ = H * M ^ 3 := by ring
  have matrix_linear_le_lem_2088 : |B * d ^ 3| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg core_arithmetic_exists_lem_828]
    exact mul_le_mul hB (pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 3) (by positivity) (by linarith [abs_nonneg B])
  have matrix_linear_lt_lem_352 : M ^ 3 ≤ H * M ^ 3 := le_mul_of_one_le_left (by positivity) hH
  calc w ^ 2 = |a ^ 3 + A * a * d ^ 2 + B * d ^ 3| := by rw [← hw, abs_of_nonneg (sq_nonneg w)]
    _ ≤ |a ^ 3 + A * a * d ^ 2| + |B * d ^ 3| := abs_add_le _ _
    _ ≤ |a ^ 3| + |A * a * d ^ 2| + |B * d ^ 3| := by gcongr; exact abs_add_le _ _
    _ ≤ 3 * H * M ^ 3 := by linarith

theorem abelian_heights_eq_lem_312 : IsAbelianHeightsEqPred34 := by
  intro E h_ideal_hyp_96 hM A B hdisc x y hy hxy
  obtain ⟨b, hb, w, hw⟩ := h_ideal_hyp_96 A B x y hxy
  have core_arithmetic_exists_lem_828 : x.den ≠ 0 := x.den_nz
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hb' : ((b : ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast polynomial_rings_eq_lem_496)
    exact hy ((mul_eq_zero.mp (by exact_mod_cast hw)).resolve_right hb')
  have hq : (w : ℚ) ^ 2 =
      (x.num : ℚ) ^ 3 + A * x.num * (x.den : ℚ) ^ 2 + B * (x.den : ℚ) ^ 3 := by
    have hx : x * x.den = x.num := Rat.mul_den_eq_num x
    have hd' : (x.den : ℚ) = (b : ℚ) ^ 2 := by exact_mod_cast hb
    rw [← hw, ← hx, hd']
    linear_combination ((b : ℚ) ^ 6) * hxy
  have hint : x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 = w ^ 2 := by
    exact_mod_cast hq.symm
  have hhom : coeffNatDegSumDef_18 (X ^ 3 + C A * X + C B) x.num x.den = w ^ 2 := by
    rw [abelian_heights_eq_lem_772, hint]
  set H : ℝ := max (max |(A : ℝ)| |(B : ℝ)|) 2
  have h_step_hyp_49376 : 2 ≤ H := le_max_right _ _
  have h_le_hyp_2816 : |(A : ℝ)| ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have h_lt_hyp_1598 : |(B : ℝ)| ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have coeff_ne_zero_of_val_lem : (x.den : ℤ) * coeffNatDegSumDef_18 (X ^ 3 + C A * X + C B) x.num x.den ≠ 0 := by
    rw [hhom]; exact mul_ne_zero (by exact_mod_cast core_arithmetic_exists_lem_828) (pow_ne_zero 2 hw0)
  have key := hM _ (separable_prop_lem_4 hdisc) (nat_deg_eq_lem_112 A B) H h_step_hyp_49376
    (coeff_abs_le_lem_62 h_le_hyp_2816 h_lt_hyp_1598 (by linarith)) x.num x.den hcop coeff_ne_zero_of_val_lem
  rw [hhom] at key
  set M : ℝ := max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| with h_step_hyp_22732
  have h_dvd_hyp_248 : (x.den : ℝ) ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp
  have hM1 : 1 ≤ M := le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr core_arithmetic_exists_lem_828) h_dvd_hyp_248
  have h_lt_hyp_2154 : 0 < M := by linarith
  have h_le_hyp_3772 : Height.logHeight₁ x = Real.log M := by
    rw [Rat.logHeight₁_eq_log_max, h_step_hyp_22732]
    congr 1
    push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    simp
  have log_height_abs_le_lem : ((x.den : ℤ) * w ^ 2).natAbs = x.den * w.natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h_ne_zero_hyp_618 : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw0
  have h_step_hyp_24460 : naturalRadical ((x.den : ℤ) * w ^ 2).natAbs ≤ naturalRadical x.den * w.natAbs := by
    rw [log_height_abs_le_lem]
    calc naturalRadical (x.den * w.natAbs ^ 2) ≤ naturalRadical x.den * naturalRadical (w.natAbs ^ 2) :=
          coprime_abs_le_lem_2 core_arithmetic_exists_lem_828 (pow_ne_zero 2 h_ne_zero_hyp_618)
      _ ≤ naturalRadical x.den * w.natAbs := by
          rw [abelian_heights_ne_zero_lem_22]; exact Nat.mul_le_mul_left _ (combinatorics_graph_le_lem_2510 h_ne_zero_hyp_618)
  have h_integral_hyp_2 : (naturalRadical ((x.den : ℤ) * w ^ 2).natAbs : ℝ) ≤ (naturalRadical x.den : ℝ) * |(w : ℝ)| := by
    have h := (Nat.cast_le (α := ℝ)).mpr h_step_hyp_24460
    push_cast [Nat.cast_natAbs, Int.cast_abs] at h
    exact h
  have hR1 : (1 : ℝ) ≤ naturalRadical ((x.den : ℤ) * w ^ 2).natAbs := by exact_mod_cast exp_le_lem_430 _
  have hr1 : (1 : ℝ) ≤ naturalRadical x.den := by exact_mod_cast exp_le_lem_430 _
  have h_lt_hyp_888 : 0 < |(w : ℝ)| := abs_pos.mpr (by exact_mod_cast hw0)
  have h_log_le_hyp_1196 : (3 - 1 - 1 / 16) * Real.log M ≤
      E * Real.log H + Real.log (naturalRadical ((x.den : ℤ) * w ^ 2).natAbs) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos h_lt_hyp_2154 _) key
    rw [Real.log_rpow h_lt_hyp_2154, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne'
      (by linarith), Real.log_rpow (by linarith)] at h
    norm_num at h ⊢
    linarith
  have h_log_hyp_434 : Real.log (naturalRadical ((x.den : ℤ) * w ^ 2).natAbs) ≤
      Real.log (naturalRadical x.den) + Real.log |(w : ℝ)| := by
    rw [← Real.log_mul (by linarith) h_lt_hyp_888.ne']
    exact Real.log_le_log (by linarith) h_integral_hyp_2
  have h_step_hyp_36958 : (w : ℝ) ^ 2 ≤ 3 * H * M ^ 3 := by
    have hR : (w : ℝ) ^ 2 =
        (x.num : ℝ) ^ 3 + A * x.num * (x.den : ℝ) ^ 2 + B * (x.den : ℝ) ^ 3 := by
      have h := congrArg (Int.cast : ℤ → ℝ) hint
      push_cast at h
      linarith
    exact abelian_heights_le_of_abs_lem_8 hR (le_max_left _ _) (Nat.cast_nonneg _) h_dvd_hyp_248 h_le_hyp_2816 h_lt_hyp_1598 (by linarith)
  have h_log_le_hyp_642 : 2 * Real.log |(w : ℝ)| ≤ Real.log 3 + Real.log H + 3 * Real.log M := by
    have h : Real.log (|(w : ℝ)| ^ 2) ≤ Real.log (3 * H * M ^ 3) :=
      Real.log_le_log (by positivity) (by rwa [sq_abs])
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h
    push_cast at h
    linarith
  have val_fld_2980 : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have val_fld_2436 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne B 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have h_log_hyp_368 : Real.log H ≤ logAbsDef A B := by
    unfold logAbsDef
    refine Real.log_le_log (by linarith) (max_le (max_le ?_ ?_) (le_max_right _ _))
    · exact val_fld_2980.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact val_fld_2436.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h_log_le_hyp_1130 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have matrix_eq_zero_lem_168 : Real.log 2 ≤ logAbsDef A B := by
    unfold logAbsDef
    exact Real.log_le_log (by norm_num) (le_max_right _ _)
  have h_log_le_hyp_354 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_4022 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h_log_le_hyp_294 : (E : ℝ) * Real.log H ≤ E * logAbsDef A B :=
    mul_le_mul_of_nonneg_left h_log_hyp_368 (Nat.cast_nonneg E)
  rw [h_le_hyp_3772]
  nlinarith

end Corollaries
