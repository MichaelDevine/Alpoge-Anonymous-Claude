module
public import Proofs.Polynomial.PolyPrimeLog3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Polynomial

private lemma aux_le_lem_9680 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    aux_sym_9553 (m * n) ≤ aux_sym_9553 m * aux_sym_9553 n := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_mul hm hn, ← Finset.prod_union_inter]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp => ?_)
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos

private lemma aux_eq_lem_1899 (n : ℕ) : aux_sym_9553 (n ^ 2) = aux_sym_9553 n := by
  unfold aux_sym_9553
  rw [Nat.primeFactors_pow n two_ne_zero]

private lemma aux_le_lem_8673 {n : ℕ} (hn : n ≠ 0) : aux_sym_9553 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

private lemma aux_le_lem_6782 (n : ℕ) : 1 ≤ aux_sym_9553 n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma poly_eq_lem_115 (A B : ℤ) : (X ^ 3 + C A * X + C B : ℤ[X]).natDegree = 3 := by
  compute_degree!

private lemma poly_coeff_le_lem_62 {A B : ℤ} {H : ℝ} (hA : |(A : ℝ)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hH : 1 ≤ H) (i : ℕ) :
    |((X ^ 3 + C A * X + C B : ℤ[X]).coeff i : ℝ)| ≤ H := by
  have hc : (X ^ 3 + C A * X + C B : ℤ[X]).coeff i =
      if i = 3 then 1 else if i = 1 then A else if i = 0 then B else 0 := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> omega
  rw [hc]
  split_ifs <;> (try simp only [Int.cast_one, Int.cast_zero, abs_one, abs_zero]) <;> linarith

private lemma aux_eq_lem_4022 (A B a d : ℤ) :
    aux_decl_911 (X ^ 3 + C A * X + C B) a d = a ^ 3 + A * a * d ^ 2 + B * d ^ 3 := by
  rw [aux_decl_911, poly_eq_lem_115]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_add, coeff_X_pow, coeff_C_mul,
    coeff_X, coeff_C]
  norm_num
  ring

private lemma poly_lem_25 {A B : ℤ} (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ((X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
  have hD : (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0 := by exact_mod_cast h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    Int.coe_castRingHom]
  set p : ℚ := (A : ℚ)
  set q : ℚ := (B : ℚ)
  have aux_sym_2511 : derivative (X ^ 3 + C p * X + C q) = 3 * X ^ 2 + C p := by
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
  rw [aux_sym_2511]
  calc _ = C (4 * p ^ 3 + 27 * q ^ 2)⁻¹ * ((27 * C q - 18 * C p * X) * (X ^ 3 + C p * X + C q) +
        (6 * C p * X ^ 2 - 9 * C q * X + 4 * C p ^ 2) * (3 * X ^ 2 + C p)) := by ring
    _ = 1 := by rw [key, ← C_mul, inv_mul_cancel₀ hD, C_1]

private lemma aux_le_lem_7660 {a A B w d M H : ℝ}
    (hw : w ^ 2 = a ^ 3 + A * a * d ^ 2 + B * d ^ 3) (ha : |a| ≤ M) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ M)
    (hA : |A| ≤ H) (hB : |B| ≤ H) (hH : 1 ≤ H) :
    w ^ 2 ≤ 3 * H * M ^ 3 := by
  have aux_sym_7333 : 0 ≤ M := aux_sym_6653.trans hd
  have t1 : |a ^ 3| ≤ M ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha 3
  have t2 : |A * a * d ^ 2| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg aux_sym_6653]
    calc |A| * |a| * d ^ 2 ≤ H * M * M ^ 2 :=
          mul_le_mul (mul_le_mul hA ha (abs_nonneg _) (by linarith [abs_nonneg A]))
            (pow_le_pow_left₀ aux_sym_6653 hd 2) (by positivity) (by positivity)
      _ = H * M ^ 3 := by ring
  have aux_sym_9222 : |B * d ^ 3| ≤ H * M ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg aux_sym_6653]
    exact mul_le_mul hB (pow_le_pow_left₀ aux_sym_6653 hd 3) (by positivity) (by linarith [abs_nonneg B])
  have aux_sym_8421 : M ^ 3 ≤ H * M ^ 3 := le_mul_of_one_le_left (by positivity) hH
  calc w ^ 2 = |a ^ 3 + A * a * d ^ 2 + B * d ^ 3| := by rw [← hw, abs_of_nonneg (sq_nonneg w)]
    _ ≤ |a ^ 3 + A * a * d ^ 2| + |B * d ^ 3| := abs_add_le _ _
    _ ≤ |a ^ 3| + |A * a * d ^ 2| + |B * d ^ 3| := by gcongr; exact abs_add_le _ _
    _ ≤ 3 * H * M ^ 3 := by linarith

theorem aux_lem_3598 : auxDef_668 := by
  intro E h_step_36126 hM A B hdisc x y hy hxy
  obtain ⟨b, hb, w, hw⟩ := h_step_36126 A B x y hxy
  have aux_sym_6653 : x.den ≠ 0 := x.den_nz
  have aux_sym_989 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hw0 : w ≠ 0 := by
    rintro rfl
    have hb' : ((b : ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 (by exact_mod_cast aux_sym_989)
    exact hy ((mul_eq_zero.mp (by exact_mod_cast hw)).resolve_right hb')
  have hq : (w : ℚ) ^ 2 =
      (x.num : ℚ) ^ 3 + A * x.num * (x.den : ℚ) ^ 2 + B * (x.den : ℚ) ^ 3 := by
    have hx : x * x.den = x.num := Rat.mul_den_eq_num x
    have hd' : (x.den : ℚ) = (b : ℚ) ^ 2 := by exact_mod_cast hb
    rw [← hw, ← hx, hd']
    linear_combination ((b : ℚ) ^ 6) * hxy
  have hint : x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 = w ^ 2 := by
    exact_mod_cast hq.symm
  have hhom : aux_decl_911 (X ^ 3 + C A * X + C B) x.num x.den = w ^ 2 := by
    rw [aux_eq_lem_4022, hint]
  set H : ℝ := max (max |(A : ℝ)| |(B : ℝ)|) 2
  have h_step_43708 : 2 ≤ H := le_max_right _ _
  have h_step_10372 : |(A : ℝ)| ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have h_step_38876 : |(B : ℝ)| ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hcop : IsCoprime x.num (x.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr x.reduced
  have aux_sym_8036 : (x.den : ℤ) * aux_decl_911 (X ^ 3 + C A * X + C B) x.num x.den ≠ 0 := by
    rw [hhom]; exact mul_ne_zero (by exact_mod_cast aux_sym_6653) (pow_ne_zero 2 hw0)
  have key := hM _ (poly_lem_25 hdisc) (poly_eq_lem_115 A B) H h_step_43708
    (poly_coeff_le_lem_62 h_step_10372 h_step_38876 (by linarith)) x.num x.den hcop aux_sym_8036
  rw [hhom] at key
  set M : ℝ := max |(x.num : ℝ)| |((x.den : ℤ) : ℝ)| with h_step_20107
  have h_step_53173 : (x.den : ℝ) ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    simp
  have hM1 : 1 ≤ M := le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr aux_sym_6653) h_step_53173
  have h_step_52482 : 0 < M := by linarith
  have h_step_13691 : Height.logHeight₁ x = Real.log M := by
    rw [Rat.logHeight₁_eq_log_max, h_step_20107]
    congr 1
    push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    simp
  have aux_sym_1276 : ((x.den : ℤ) * w ^ 2).natAbs = x.den * w.natAbs ^ 2 := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have h_step_17665 : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hw0
  have h_step_21665 : aux_sym_9553 ((x.den : ℤ) * w ^ 2).natAbs ≤ aux_sym_9553 x.den * w.natAbs := by
    rw [aux_sym_1276]
    calc aux_sym_9553 (x.den * w.natAbs ^ 2) ≤ aux_sym_9553 x.den * aux_sym_9553 (w.natAbs ^ 2) :=
          aux_le_lem_9680 aux_sym_6653 (pow_ne_zero 2 h_step_17665)
      _ ≤ aux_sym_9553 x.den * w.natAbs := by
          rw [aux_eq_lem_1899]; exact Nat.mul_le_mul_left _ (aux_le_lem_8673 h_step_17665)
  have h_step_3470 : (aux_sym_9553 ((x.den : ℤ) * w ^ 2).natAbs : ℝ) ≤ (aux_sym_9553 x.den : ℝ) * |(w : ℝ)| := by
    have h := (Nat.cast_le (α := ℝ)).mpr h_step_21665
    push_cast [Nat.cast_natAbs, Int.cast_abs] at h
    exact h
  have hR1 : (1 : ℝ) ≤ aux_sym_9553 ((x.den : ℤ) * w ^ 2).natAbs := by exact_mod_cast aux_le_lem_6782 _
  have hr1 : (1 : ℝ) ≤ aux_sym_9553 x.den := by exact_mod_cast aux_le_lem_6782 _
  have h_step_22472 : 0 < |(w : ℝ)| := abs_pos.mpr (by exact_mod_cast hw0)
  have h_step_54876 : (3 - 1 - 1 / 16) * Real.log M ≤
      E * Real.log H + Real.log (aux_sym_9553 ((x.den : ℤ) * w ^ 2).natAbs) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos h_step_52482 _) key
    rw [Real.log_rpow h_step_52482, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne'
      (by linarith), Real.log_rpow (by linarith)] at h
    norm_num at h ⊢
    linarith
  have h_step_44854 : Real.log (aux_sym_9553 ((x.den : ℤ) * w ^ 2).natAbs) ≤
      Real.log (aux_sym_9553 x.den) + Real.log |(w : ℝ)| := by
    rw [← Real.log_mul (by linarith) h_step_22472.ne']
    exact Real.log_le_log (by linarith) h_step_3470
  have h_step_32634 : (w : ℝ) ^ 2 ≤ 3 * H * M ^ 3 := by
    have hR : (w : ℝ) ^ 2 =
        (x.num : ℝ) ^ 3 + A * x.num * (x.den : ℝ) ^ 2 + B * (x.den : ℝ) ^ 3 := by
      have h := congrArg (Int.cast : ℤ → ℝ) hint
      push_cast at h
      linarith
    exact aux_le_lem_7660 hR (le_max_left _ _) (Nat.cast_nonneg _) h_step_53173 h_step_10372 h_step_38876 (by linarith)
  have h_step_33534 : 2 * Real.log |(w : ℝ)| ≤ Real.log 3 + Real.log H + 3 * Real.log M := by
    have h : Real.log (|(w : ℝ)| ^ 2) ≤ Real.log (3 * H * M ^ 3) :=
      Real.log_le_log (by positivity) (by rwa [sq_abs])
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith), Real.log_pow] at h
    push_cast at h
    linarith
  have aux_sym_5044 : |(A : ℝ)| ≤ |(A : ℝ)| ^ 3 := by
    rcases eq_or_ne A 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(A : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have aux_sym_4104 : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne B 0 with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ |(B : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      exact le_self_pow₀ this (by norm_num)
  have h_step_39491 : Real.log H ≤ logDef_64 A B := by
    unfold logDef_64
    refine Real.log_le_log (by linarith) (max_le (max_le ?_ ?_) (le_max_right _ _))
    · exact aux_sym_5044.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact aux_sym_4104.trans ((le_max_right _ _).trans (le_max_left _ _))
  have h_step_52238 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  have aux_sym_5952 : Real.log 2 ≤ logDef_64 A B := by
    unfold logDef_64
    exact Real.log_le_log (by norm_num) (le_max_right _ _)
  have h_step_17757 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h : Real.log 3 ≤ Real.log (2 ^ 2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have h_step_11388 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_14704 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have h_step_15213 : (E : ℝ) * Real.log H ≤ E * logDef_64 A B :=
    mul_le_mul_of_nonneg_left h_step_39491 (Nat.cast_nonneg E)
  rw [h_step_13691]
  nlinarith

end AuxNs3019
