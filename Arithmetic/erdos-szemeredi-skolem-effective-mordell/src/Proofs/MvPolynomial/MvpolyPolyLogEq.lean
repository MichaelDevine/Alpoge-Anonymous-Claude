module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq30
public import Proofs.Prime.PrimeLogFinsetEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem eq_of_poly_lem_299 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    aux_sym_2598 (mvpolyPolyDef_24 d f) x y = aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y * x * y := by
  simp [mvpolyPolyDef_24, aux_sym_2598]

theorem lt_of_log_lem_6 {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem aux_lt_lem_852 {d ε a h lx lF aux_sym_966 aux_sym_8911 off σ K N : ℝ} (hd : 2 ≤ d) (aux_sym_3785 : ε ≤ 1) (h_step_37184 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + aux_sym_8911) (hF : lF ≤ d * a + K + aux_sym_966) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < aux_sym_966 + aux_sym_8911 := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem aux_lem_16612 (D t : ℕ) : sqrtDef_29 (logDef_85 D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have aux_sym_9572 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_6035 : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have h_step_38926 : 2 ≤ κ := by linarith
  have h_step_18868 : 0 < κ := by linarith
  refine ⟨h_step_38926, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have aux_sym_7333 : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have aux_sym_2439 : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have aux_sym_1386 : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg aux_sym_2439 (by positivity)
    nlinarith
  have h_step_32777 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
    one_add_mul_le_pow (by have : 0 ≤ 1 / M := by positivity
                           linarith) _
  have h4 : (19 : ℝ) / 15 ≤ 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) := by
    have hc : ((4 * (t + 1) ^ 2 : ℕ) : ℝ) = 4 * T ^ 2 := by
      rw [hT]
      push_cast
      ring
    rw [hc, hM]
    have : (4 : ℝ) / 15 ≤ 4 * T ^ 2 * (1 / (3 * T * (3 * T + 2))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpow2 : 2 ≤ (1 + 1 / M) ^ (12 * (t + 1) ^ 2) := by
    have h12 : 12 * (t + 1) ^ 2 = 4 * (t + 1) ^ 2 * 3 := by ring
    rw [h12, pow_mul]
    have h_step_9170 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans h_step_32777
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) h_step_9170 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have aux_sym_3753 : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have h_step_54537 : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg aux_sym_2439 _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : logDef_85 D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold logDef_85
    ring
  have hpn : q ^ logDef_85 D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ logDef_85 D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one aux_sym_2439 aux_sym_1386 (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg aux_sym_2439 _) hqm _
  have h_step_12366 : (D : ℝ) * q ^ logDef_85 D t ≤ 1 :=
    calc (D : ℝ) * q ^ logDef_85 D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have h_step_25404 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ logDef_85 D t = (D * q ^ logDef_85 D t) * κ ^ (2 * logDef_85 D t) := by
        rw [h_step_25404, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * logDef_85 D t) := mul_le_mul_of_nonneg_right h_step_12366 (by positivity)
    _ = κ ^ (2 * logDef_85 D t) := one_mul _

theorem aux_lem_16396 (hF : polyDef_144) (hP : primeLogFinsetDef_6) : auxDef_10572 := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy h_step_16030
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have aux_sym_6653 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_9449 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y ≠ 0 := ne_zero_of_poly_lem_4 hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← eq_of_poly_lem_282 d f]
    apply le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have h_step_25146 : 0 < AuxNs382 f := by linarith
  have h_step_19180 : 0 ≤ Real.log (AuxNs382 f) := Real.log_nonneg aux_sym_9303
  have hσ : 0 ≤ aux_decl_1018 S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have h_step_11388 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have aux_sym_3785 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have h_step_215 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((auxDef_2416 t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((auxDef_2416 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold auxDef_2416; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ (logDef_85 (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (auxDef_8614 C d t : ℝ) = ((d : ℝ) + 6) * ((C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (logDef_85 (d + 2) t : ℝ) := by
    unfold auxDef_8614; push_cast; ring
  have h_step_8187 : 1 + Real.log (AuxNs382 f) ≤ 1 + Real.log (AuxNs382 f) + aux_decl_1018 S := by linarith
  have h_step_14040 : (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) ≤ (auxDef_8614 C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (logDef_85 (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have h_step_34576 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logDef_85 (d + 2) t : ℝ)) *
      (1 + Real.log (AuxNs382 f) + aux_decl_1018 S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logDef_85 (d + 2) t : ℝ) ≤ ε * (auxDef_8614 C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (logDef_85 (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logDef_85 (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, h_step_215]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (auxDef_8614 C d t : ℝ) * (1 + Real.log (AuxNs382 f) + aux_decl_1018 S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((auxDef_8614 C d t : ℝ) * (1 + Real.log (AuxNs382 f) + aux_decl_1018 S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left h_step_16030 hε0.le
  have h_step_28867 : Real.log 2 + Real.log (AuxNs382 f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (logDef_85 (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW h_step_8187 (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, h_step_12265⟩ := hP S hS (aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y) x y hF0 hx hy.ne'
  have h_step_5230 : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) h_step_12265
  have h_step_660 : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) h_step_12265
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have h_step_33407 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_8430 : |α| ≤ AuxNs382 f := le_of_poly_eval_lem_2 hfd (by omega) aux_sym_706 aux_sym_9303 h_step_33407
  have aux_sym_6589 := eval_eq_of_poly_lem_15 (K := ℝ) hfd.le x y hY.ne'
  have h_step_37854 : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ) = 0 := by rw [aux_sym_6589, ← heq, h_step_33407, mul_zero]
    exact_mod_cast this
  apply lt_of_log_lem_6 hY (mul_pos h_step_37854 h_step_5230)
  rw [Real.log_mul h_step_37854.ne' h_step_5230.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have h_step_37184 : Real.log y ≤ Real.log (auxDef_10087 x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (auxDef_10087 x y) := Real.log_le_log hX (le_max_left _ _)
    have h_step_40378 : (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) : ℝ) * (1 + Real.log (aux_sym_9593 (mvpolyPolyDef_24 d f))) ≤
        Real.log (auxDef_10087 x y) := by
      rw [hLc]
      calc _ ≤ (auxDef_8614 C d t : ℝ) * (1 + Real.log (AuxNs382 f) + aux_decl_1018 S) :=
            mul_le_mul h_step_14040 h_step_8187 (by linarith) (by linarith)
        _ ≤ Real.log y := h_step_16030
        _ ≤ _ := h_step_37184
    have h_step_42222 : aux_sym_2598 (mvpolyPolyDef_24 d f) x y ≠ 0 := by
      rw [eq_of_poly_lem_299]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ logDef_85 (d + 2) t := Nat.le_add_left 2 _
    have h_step_13652 : sqrtDef_29 (logDef_85 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := aux_lem_16612 (d + 2) t
    have h_step_54220 : mvpolyPrimeLogDef_4 (logDef_85 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((auxDef_2416 t : ℕ) : ℝ) + 1))
        (C (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t)) (mvpolyPolyDef_24 d f) :=
      hC (logDef_85 (d + 2) t) (d + 2) (auxDef_2416 t) h2n (by omega) _ h_step_13652 _ hG
    have hSB := h_step_54220 S hS x y hxy h_step_42222 h_step_40378
    rw [eq_of_poly_lem_299, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ AuxNs382 f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := eval_le_of_poly_lem_5 hfd (by linarith : (1 : ℝ) ≤ AuxNs382 f + 1) hrR (by linarith : |α| ≤ AuxNs382 f + 1)
    rw [h_step_33407, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have h_step_11949 : |((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) := by
      rw [aux_sym_6589, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have h_step_21006 : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * AuxNs382 f := mul_pos h_step_21006 h_step_25146
    have aux_sym_838 : (0 : ℝ) < (AuxNs382 f + 1) ^ d := pow_pos (by linarith) d
    have h_step_46597 : Real.log |((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (AuxNs382 f) + (d : ℝ) * Real.log (AuxNs382 f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) h_step_11949
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 aux_sym_838) h_step_37854).ne', Real.log_mul (mul_pos p2 aux_sym_838).ne' h_step_37854.ne',
        Real.log_mul p2.ne' aux_sym_838.ne', Real.log_mul h_step_21006.ne' h_step_25146.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((logDef_85 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (logDef_85 (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h_step_33515 : Real.log d + Real.log (AuxNs382 f) + (d : ℝ) * Real.log (AuxNs382 f + 1) +
        (((logDef_85 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * aux_decl_1018 S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_step_21006
      have e2 : Real.log (AuxNs382 f + 1) ≤ 1 + Real.log (AuxNs382 f) := by
        have := Real.log_le_log (by linarith) (show AuxNs382 f + 1 ≤ 2 * AuxNs382 f by linarith)
        rw [Real.log_mul two_ne_zero h_step_25146.ne'] at this
        linarith
      have aux_sym_7858 : (d : ℝ) * Real.log (AuxNs382 f + 1) ≤ d * (1 + Real.log (AuxNs382 f)) :=
        mul_le_mul_of_nonneg_left e2 h_step_21006.le
      have aux_sym_755 : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), h_step_21006]
      have aux_sym_6595 : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (AuxNs382 f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), h_step_21006]) h_step_19180
      have aux_sym_8197 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * aux_decl_1018 S := by positivity
      have h_step_33036 : 0 ≤ (logDef_85 (d + 2) t : ℝ) * Real.log (AuxNs382 f) := mul_nonneg aux_sym_1930 h_step_19180
      have aux_sym_8291 := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact aux_lt_lem_852 aux_sym_6653 aux_sym_3785 h_step_37184 hxh hSB hoff h_step_46597 h_step_33515
  ·
    push_neg at h1
    have h_step_22731 : 0 < Real.log |α - x / y| := Real.log_pos h1
    have h_step_54295 : -(Real.log 2 + Real.log (AuxNs382 f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * AuxNs382 f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero h_step_25146.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : AuxNs382 f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have aux_sym_1561 : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) aux_sym_1561
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem aux_lem_8194 : auxDef_10572 := aux_lem_16396 aux_lem_11503 aux_lem_21451

end aux_sym_5167.AuxNs191
