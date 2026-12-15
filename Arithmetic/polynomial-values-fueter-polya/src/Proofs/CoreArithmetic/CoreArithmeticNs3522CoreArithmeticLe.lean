module
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3522NormZmodLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3522ZmodLe48
public import Proofs.CombinatoricsGraph.NatCardProdLe

@[expose] public section

namespace CoreArithmeticNs3522

theorem core_arithmetic_le_of_log_prime_lem {p l T : ℕ} (hp : p.Prime) (hl : l.Prime) (matrix_linear_eq_lem_8968 : 2 * p < l)
    {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) (hT : mvpolyPolyMvpolyDef_354 p c₀ l * l ≤ T)
    (h_eq_hyp_6426 : 10 * (p : ℝ) ^ 2 * (Nat.log 2 p + 2) * (2 + Real.log T) ^ 2 ≤ (l : ℝ) ^ ((1 : ℝ) / 4))
    (a₀ d₀ : ZMod p) :
    (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤ cardZmodZmodDef p (mvpolyPolyMvpolyDef_354 p c₀ l * l) a₀ d₀ := by
  set c₁ := mvpolyPolyMvpolyDef_354 p c₀ l with h_step_hyp_52120
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := hl.two_le
  have h_le_hyp_9200 : p ≤ c₁ := zmod_le_lem_48 p c₀ l
  have h_lt_hyp_2138 : c₁ < 2 * p := core_arithmetic_lt_of_zmod_lem c₀ l
  have hcop : p.Coprime (c₁ * l) := coprime_prop_of_prime_zmod_lem hp hc₀ hl (by omega)
  have hN := log_le_of_prime_coprime_lem hp hl h_le_hyp_9200 (by omega) hcop a₀ d₀
  have h_ne_zero_hyp_634 : 0 < c₁ := by omega
  have h_step_hyp_29426 : c₁.Coprime l :=
    ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => absurd (Nat.le_of_dvd h_ne_zero_hyp_634 hd) (by omega)).symm
  have h_le_hyp_7034 : (c₁ * l).totient = c₁.totient * (l - 1) := by
    rw [Nat.totient_mul h_step_hyp_29426, Nat.totient_prime hl]
  have diff_on_diff_exists_lem_8 : Nat.log 2 c₁ ≤ Nat.log 2 p + 1 := by
    have h1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have h2 : c₁ < 2 ^ (Nat.log 2 p + 2) := by
      rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow h_ne_zero_hyp_634.ne' h2
    omega
  have h_step_hyp_25648 : c₁ ≤ (Nat.log 2 p + 2) * c₁.totient :=
    (Nat.abs_le_lem_1008 c₁).trans (Nat.mul_le_mul_right _ (by omega))
  set P : ℝ := (p : ℝ) with hP
  set L : ℝ := (l : ℝ) with hL
  set K : ℝ := (Nat.log 2 p : ℝ) with hK
  set C : ℝ := (c₁ : ℝ) with hC
  set F : ℝ := (c₁.totient : ℝ) with hF
  set X := Real.log T with hX
  have hP2 : (2 : ℝ) ≤ P := by rw [hP]; exact_mod_cast hp2
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have h_le_hyp_1434 : P ≤ C := by rw [hP, hC]; exact_mod_cast h_le_hyp_9200
  have h_le_hyp_646 : C ≤ 2 * P := by rw [hP, hC]; exact_mod_cast h_lt_hyp_2138.le
  have h_le_hyp_4022 : (0 : ℝ) < L := by rw [hL]; exact_mod_cast hl.pos
  have hF : P ≤ (K + 2) * F := by
    have : (c₁ : ℝ) ≤ ((Nat.log 2 p : ℕ) + 2) * (c₁.totient : ℝ) := by exact_mod_cast h_step_hyp_25648
    linarith
  have hcast : ((c₁ * l : ℕ) : ℝ) = C * L := by push_cast; ring
  have val_fld_5822 : (1 : ℝ) ≤ T := by
    have : 1 ≤ c₁ * l := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h_ne_zero_hyp_634.ne' hl.ne_zero)
    exact_mod_cast this.trans hT
  have h_step_hyp_61424 : 0 ≤ X := Real.log_nonneg val_fld_5822
  have h_mem_hyp_2608 : 0 ≤ Real.log ((c₁ * l : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h_ne_zero_hyp_634.ne' hl.ne_zero)
  have hYX : Real.log ((c₁ * l : ℕ) : ℝ) ≤ X := by
    apply Real.log_le_log (by rw [hcast]; positivity)
    exact_mod_cast hT
  set R : ℝ := L ^ ((1 : ℝ) / 4) with hR
  set S : ℝ := L ^ ((3 : ℝ) / 4) with hS
  have hSR : S * R = L := by
    rw [hS, hR, ← Real.rpow_add h_le_hyp_4022]; norm_num
  have h_step_hyp_53540 : R ^ 4 = L := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_4022.le]; norm_num
  have hS0 : 0 ≤ S := by positivity
  set A : ℝ := 10 * P ^ 2 * (K + 2) * (2 + X) ^ 2 with hA
  have h_step_hyp_11562 : A ≤ R := h_eq_hyp_6426
  have h_step_hyp_32988 : 40 * P ^ 2 * (K + 2) ≤ A := by
    have : (4 : ℝ) ≤ (2 + X) ^ 2 := by nlinarith
    calc 40 * P ^ 2 * (K + 2) = 10 * P ^ 2 * (K + 2) * 4 := by ring
      _ ≤ A := by rw [hA]; gcongr
  have h_le_hyp_4864 : 800 * P ^ 4 * (K + 2) ≤ L := by
    have h_ne_zero_hyp_1368 : 0 ≤ 40 * P ^ 2 * (K + 2) := by positivity
    have h1 : (40 * P ^ 2 * (K + 2)) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ h_ne_zero_hyp_1368 (h_step_hyp_32988.trans h_step_hyp_11562) 4
    rw [h_step_hyp_53540] at h1
    have hK1 : 1 ≤ K + 2 := by linarith
    have hP1 : 1 ≤ P ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 800 * P ^ 4 * (K + 2) ≤ (40 * P ^ 2 * (K + 2)) ^ 4 := by
      have h3 : 1 ≤ P ^ 4 * (K + 2) ^ 3 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hK1)
      have h4 : 0 ≤ P ^ 4 * (K + 2) := by positivity
      calc 800 * P ^ 4 * (K + 2) = 800 * (P ^ 4 * (K + 2)) * 1 := by ring
        _ ≤ 2560000 * (P ^ 4 * (K + 2)) * (P ^ 4 * (K + 2) ^ 3) := by gcongr; norm_num
        _ = (40 * P ^ 2 * (K + 2)) ^ 4 := by ring
    linarith
  have val_fld_5648 : 12 ≤ L := by
    have h_norm_lt_hyp_22 : (2 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
    have : (800 : ℝ) * 2 ^ 4 * 2 ≤ 800 * P ^ 4 * (K + 2) := by gcongr; linarith
    linarith
  have hD0 : 0 < P * (K + 2) := by positivity
  set q : ℝ := 1 / (P * (K + 2)) with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := by positivity
  have hu : (L - 1) / (P * L) ≤ 1 / P - 1 / (C * L) := by
    have : 1 / (C * L) ≤ 1 / (P * L) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    have e : (L - 1) / (P * L) = 1 / P - 1 / (P * L) := by field_simp
    linarith
  have hu0 : 0 ≤ (L - 1) / (P * L) := div_nonneg (by linarith) (by positivity)
  have h_eq_hyp_1326 : (L - 3) * q ≤ F * (L - 1) * (1 / P - 1 / (C * L)) ^ 2 := by
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    have h1 : F * (L - 1) * ((L - 1) / (P * L)) ^ 2 ≤ F * (L - 1) * (1 / P - 1 / (C * L)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 2) (mul_nonneg hF0 (by linarith))
    refine le_trans ?_ h1
    have h_mem_hyp_926 : q * P ^ 2 ≤ F := by
      rw [hq, div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0]
      have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ P)
      linarith
    set W : ℝ := (L - 1) ^ 3 / (P ^ 2 * L ^ 2) with h_eq_hyp_5796
    have e : F * (L - 1) * ((L - 1) / (P * L)) ^ 2 = F * W := by
      rw [h_eq_hyp_5796]; field_simp
    rw [e]
    have hw : 0 ≤ W := div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    have hW : L - 3 ≤ P ^ 2 * W := by
      have e2 : P ^ 2 * W = (L - 1) ^ 3 / L ^ 2 := by
        rw [h_eq_hyp_5796]; field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      have matrix_linear_eq_lem_9940 : (L - 1) ^ 3 = (L - 3) * L ^ 2 + (3 * L - 1) := by ring
      linarith
    calc (L - 3) * q ≤ P ^ 2 * W * q := mul_le_mul_of_nonneg_right hW polynomial_rings_eq_lem_1442.le
      _ = q * P ^ 2 * W := by ring
      _ ≤ F * W := mul_le_mul_of_nonneg_right h_mem_hyp_926 hw
  have val_fld_2826 : 2 * C * S * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 ≤ 2 / 5 * L * q := by
    calc 2 * C * S * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 ≤ 2 * (2 * P) * S * (2 + X) ^ 2 := by
          gcongr
      _ = 2 / 5 * S * A * q := by rw [hA, hq]; field_simp; ring
      _ ≤ 2 / 5 * S * R * q := by gcongr
      _ = 2 / 5 * L * q := by rw [mul_assoc (2 / 5 : ℝ) S R, hSR]
  have val_fld_1674 : C ^ 3 ≤ 1 / 100 * L * q := by
    calc C ^ 3 ≤ (2 * P) ^ 3 := by gcongr
      _ = 1 / 100 * (800 * P ^ 4 * (K + 2)) * q := by rw [hq]; field_simp; ring
      _ ≤ 1 / 100 * L * q := by gcongr
  have hgoal : L / (3 * P * (K + 2)) = L * q / 3 := by rw [hq]; field_simp
  rw [hgoal]
  refine le_trans ?_ hN
  rw [h_le_hyp_7034, hcast]
  have hsub : (((c₁.totient * (l - 1) : ℕ)) : ℝ) = F * (L - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]
  rw [hcast] at val_fld_2826
  have h12 : 12 * q ≤ L * q := mul_le_mul_of_nonneg_right val_fld_5648 polynomial_rings_eq_lem_1442.le
  linarith

end CoreArithmeticNs3522
