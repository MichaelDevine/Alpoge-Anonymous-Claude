module
public import Proofs.PolynomialRings.RothMvpolyPolyEq
public import Proofs.WittSubspace.RothPadicNormLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

theorem witt_subspace_eq_of_poly_lem_6 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolyPolyDef_4 d f) x y = polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y * x * y := by
  simp [mvpolyPolyPolyDef_4, polynomial_rings_eq_of_mvpoly_poly_lem_288]

theorem witt_subspace_lt_of_log_lem {y e B : ℝ} (hy : 0 < y) (hB : 0 < B) (h : Real.log y * e < Real.log B) :
    y ^ e < B := by
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log hB]
  exact Real.exp_lt_exp.mpr h

theorem witt_subspace_lt_lem_124 {d ε a h lx lF abelianHeightsDef_64 artinGaloisDef_1300 off σ K N : ℝ} (hd : 2 ≤ d) (prop_fld_734 : ε ≤ 1) (h_mem_hyp_2864 : a ≤ h)
    (hxh : lx ≤ h) (hSB : (d + 2 - (2 + 2 / 3 * ε) - 2 * (ε / 12)) * h < off + N * σ)
    (hoff : off ≤ lF + lx + a + artinGaloisDef_1300) (hF : lF ≤ d * a + K + abelianHeightsDef_64) (hK : K + N * σ ≤ ε * a / 6) :
    a * (-2 - ε) < abelianHeightsDef_64 + artinGaloisDef_1300 := by
  have h5 : 0 ≤ (d - 1 - 5 / 6 * ε) * (h - a) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem witt_subspace_eq_lem_1786 (D t : ℕ) : IsSqrtLePred14 (polynomialRingsDef_792 D t) D (2 + 2 / (3 * ((t : ℝ) + 1))) := by
  left
  set T : ℝ := (t : ℝ) + 1 with hT
  have val_fld_5822 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have val_fld_2864 : 0 < T := by linarith
  have prop_fld_1244 : 0 < 2 / (3 * T) := by positivity
  set κ : ℝ := 2 + 2 / (3 * T) with hκ
  have h_step_hyp_44066 : 2 ≤ κ := by linarith
  have h_le_hyp_5262 : 0 < κ := by linarith
  refine ⟨h_step_hyp_44066, ?_⟩
  set s : ℝ := 1 / κ with hs
  have hseq : s = 3 * T / (6 * T + 2) := by
    rw [hs, hκ]
    field_simp
    ring
  have hs1 : s ≤ 1 := by rw [hseq, div_le_one (by positivity)]; linarith
  set M : ℝ := 3 * T * (3 * T + 2) with hM
  have prop_fld_1538 : 0 < M := by positivity
  set q : ℝ := 4 * s * (1 - s) with hq
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := mul_nonneg (by positivity) (by linarith)
  have hqa : q * (1 + 1 / M) = 1 := by
    rw [hq, hseq, hM]
    field_simp
    ring
  have polynomial_rings_eq_lem_774 : q ≤ 1 := by
    have : 0 ≤ q * (1 / M) := mul_nonneg polynomial_rings_eq_lem_1442 (by positivity)
    nlinarith
  have h_step_hyp_37110 : 1 + ((4 * (t + 1) ^ 2 : ℕ) : ℝ) * (1 / M) ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) :=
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
    have h_eq_hyp_1574 : (19 : ℝ) / 15 ≤ (1 + 1 / M) ^ (4 * (t + 1) ^ 2) := h4.trans h_step_hyp_37110
    calc (2 : ℝ) ≤ (19 / 15) ^ 3 := by norm_num
      _ ≤ ((1 + 1 / M) ^ (4 * (t + 1) ^ 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) h_eq_hyp_1574 3
  have hqm : q ^ (12 * (t + 1) ^ 2) ≤ 1 / 2 := by
    have matrix_linear_le_lem_796 : q ^ (12 * (t + 1) ^ 2) * (1 + 1 / M) ^ (12 * (t + 1) ^ 2) = 1 := by
      rw [← mul_pow, hqa, one_pow]
    have h_le_hyp_15018 : 0 ≤ q ^ (12 * (t + 1) ^ 2) := pow_nonneg polynomial_rings_eq_lem_1442 _
    nlinarith
  have hdk : (D : ℝ) < 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) D
  have hn : polynomialRingsDef_792 D t = 12 * (t + 1) ^ 2 * (Nat.log 2 D + 1) + 2 := by
    unfold polynomialRingsDef_792
    ring
  have hpn : q ^ polynomialRingsDef_792 D t ≤ (1 / 2) ^ (Nat.log 2 D + 1) :=
    calc q ^ polynomialRingsDef_792 D t ≤ q ^ (12 * (t + 1) ^ 2 * (Nat.log 2 D + 1)) :=
          pow_le_pow_of_le_one polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774 (by omega)
      _ = (q ^ (12 * (t + 1) ^ 2)) ^ (Nat.log 2 D + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 D + 1) := pow_le_pow_left₀ (pow_nonneg polynomial_rings_eq_lem_1442 _) hqm _
  have h_step_hyp_14018 : (D : ℝ) * q ^ polynomialRingsDef_792 D t ≤ 1 :=
    calc (D : ℝ) * q ^ polynomialRingsDef_792 D t ≤ D * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg D)
      _ ≤ 2 ^ (Nat.log 2 D + 1) * (1 / 2) ^ (Nat.log 2 D + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  have h_log_hyp_244 : 4 * (κ - 1) = q * κ ^ 2 := by
    rw [hq, hs]
    field_simp
  calc (D : ℝ) * (4 * (κ - 1)) ^ polynomialRingsDef_792 D t = (D * q ^ polynomialRingsDef_792 D t) * κ ^ (2 * polynomialRingsDef_792 D t) := by
        rw [h_log_hyp_244, mul_pow, ← pow_mul]; ring
    _ ≤ 1 * κ ^ (2 * polynomialRingsDef_792 D t) := mul_le_mul_of_nonneg_right h_step_hyp_14018 (by positivity)
    _ = κ ^ (2 * polynomialRingsDef_792 D t) := one_mul _

theorem witt_subspace_ne_zero_lem_144 (hF : IsPolyIrredNatDegLePred) (hP : IsPadicNormLogPrimeNeZeroPred) : IsPolynomialRingsEqPred1242 := by
  intro C hC d t hd f hfd hirr α hα S hS x y hx hy hxy h_finrank_le_hyp_52
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hX : (0 : ℝ) < |(x : ℝ)| := abs_pos.mpr (by exact_mod_cast hx)
  have core_arithmetic_exists_lem_828 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y ≠ 0 := polynomial_rings_ne_zero_of_poly_irred_lem hfd hd hirr x y hy.ne'
  obtain ⟨hG, hLc⟩ := hF d f hfd hd hirr
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← supp_mem_of_poly_lem_2 d f]
    apply supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have h_lt_hyp_998 : 0 < coefficientNorm f := by linarith
  have h_log_abs_hyp_6 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg val_fld_5668
  have hσ : 0 ≤ logSum S :=
    Finset.sum_nonneg fun l hl => Real.log_nonneg (by exact_mod_cast (hS l hl).one_lt.le)
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have prop_fld_734 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  have h_tendsto_hyp_2 : ε * ((t : ℝ) + 1) = 1 := by rw [hε]; field_simp
  have hκ : (2 : ℝ) / (3 * ((t : ℝ) + 1)) = 2 / 3 * ε := by rw [hε]; field_simp
  have hβ : 1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1) = ε / 12 := by
    rw [hε, show ((polynomialRingsDef_224 t : ℕ) : ℝ) + 1 = 12 * ((t : ℝ) + 1) by unfold polynomialRingsDef_224; push_cast; ring]
    field_simp
  have hc0 : (0 : ℝ) ≤ (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ (polynomialRingsDef_792 (d + 2) t : ℝ) := Nat.cast_nonneg _
  have hT : (polynomialRingsDef_788 C d t : ℝ) = ((d : ℝ) + 6) * ((C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) +
      8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (polynomialRingsDef_792 (d + 2) t : ℝ) := by
    unfold polynomialRingsDef_788; push_cast; ring
  have h_step_hyp_9322 : 1 + Real.log (coefficientNorm f) ≤ 1 + Real.log (coefficientNorm f) + logSum S := by linarith
  have h_card_hyp_30 : (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) ≤ (polynomialRingsDef_788 C d t : ℝ) := by
    have : 0 ≤ ((d : ℝ) + 6) * (8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) + 6 * ((t : ℝ) + 1) * (polynomialRingsDef_792 (d + 2) t : ℝ) := by
      positivity
    rw [hT]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hc0]
  have h_eq_hyp_6022 : (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (polynomialRingsDef_792 (d + 2) t : ℝ)) *
      (1 + Real.log (coefficientNorm f) + logSum S) ≤ ε * Real.log y := by
    have h1 : 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (polynomialRingsDef_792 (d + 2) t : ℝ) ≤ ε * (polynomialRingsDef_788 C d t : ℝ) := by
      rw [hT]
      have e : ε * (((d : ℝ) + 6) * ((C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) + 8 * ((d : ℝ) + 4) * ((t : ℝ) + 1)) +
          6 * ((t : ℝ) + 1) * (polynomialRingsDef_792 (d + 2) t : ℝ)) = ((d : ℝ) + 6) * (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) * ε +
          (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (polynomialRingsDef_792 (d + 2) t : ℝ)) * (ε * ((t : ℝ) + 1)) := by ring
      rw [e, h_tendsto_hyp_2]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 6) hc0) hε0.le
      linarith
    calc _ ≤ ε * (polynomialRingsDef_788 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = ε * ((polynomialRingsDef_788 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S)) := by ring
      _ ≤ ε * Real.log y := mul_le_mul_of_nonneg_left h_finrank_le_hyp_52 hε0.le
  have h_log_hyp_288 : Real.log 2 + Real.log (coefficientNorm f) < ε * Real.log y := by
    have hW : (1 : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) + 6 * (polynomialRingsDef_792 (d + 2) t : ℝ) := by nlinarith
    have := mul_le_mul hW h_step_hyp_9322 (by linarith) (by linarith)
    nlinarith
  obtain ⟨hoff, h_step_hyp_13910⟩ := hP S hS (polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y) x y hF0 hx hy.ne'
  have h_lt_hyp_200 : 0 < ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ) :=
    lt_of_lt_of_le (by positivity) h_step_hyp_13910
  have h_log_le_hyp_12 : -(Real.log |(x : ℝ)| + Real.log y) ≤
      Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
    have := Real.log_le_log (by positivity) h_step_hyp_13910
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul hX.ne' (abs_pos.mpr hY.ne').ne',
      abs_of_pos hY] at this
    linarith
  have h_eq_zero_hyp_98 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_hyp_9590 : |α| ≤ coefficientNorm f := abs_le_of_poly_nat_deg_lem_2 hfd (by omega) core_arithmetic_eq_zero_lem_46 val_fld_5668 h_eq_zero_hyp_98
  have core_arithmetic_eq_lem_15176 := polynomial_rings_eq_of_poly_nat_deg_lem_2 (K := ℝ) hfd.le x y hY.ne'
  have h_ne_zero_hyp_1368 : 0 < |α - x / y| := by
    refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hF0 ?_)
    have : ((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ) = 0 := by rw [core_arithmetic_eq_lem_15176, ← heq, h_eq_zero_hyp_98, mul_zero]
    exact_mod_cast this
  apply witt_subspace_lt_of_log_lem hY (mul_pos h_ne_zero_hyp_1368 h_lt_hyp_200)
  rw [Real.log_mul h_ne_zero_hyp_1368.ne' h_lt_hyp_200.ne']
  by_cases h1 : |α - x / y| ≤ 1
  ·
    have h_mem_hyp_2864 : Real.log y ≤ Real.log (mvpolyPolyAbsDef_56 x y) :=
      Real.log_le_log hY (le_max_of_le_right (le_abs_self _))
    have hxh : Real.log |(x : ℝ)| ≤ Real.log (mvpolyPolyAbsDef_56 x y) := Real.log_le_log hX (le_max_left _ _)
    have h_log_hyp_376 : (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) : ℝ) * (1 + Real.log (PolynomialRingsNs2010 (mvpolyPolyPolyDef_4 d f))) ≤
        Real.log (mvpolyPolyAbsDef_56 x y) := by
      rw [hLc]
      calc _ ≤ (polynomialRingsDef_788 C d t : ℝ) * (1 + Real.log (coefficientNorm f) + logSum S) :=
            mul_le_mul h_card_hyp_30 h_step_hyp_9322 (by linarith) (by linarith)
        _ ≤ Real.log y := h_finrank_le_hyp_52
        _ ≤ _ := h_mem_hyp_2864
    have h_nonempty_hyp_28 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolyPolyDef_4 d f) x y ≠ 0 := by
      rw [witt_subspace_eq_of_poly_lem_6]; exact mul_ne_zero (mul_ne_zero hF0 hx) hy.ne'
    have h2n : 2 ≤ polynomialRingsDef_792 (d + 2) t := Nat.le_add_left 2 _
    have h_step_hyp_15468 : IsSqrtLePred14 (polynomialRingsDef_792 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) := witt_subspace_eq_lem_1786 (d + 2) t
    have h_step_hyp_61280 : IsLogPrimeCoprimeNeZeroPred (polynomialRingsDef_792 (d + 2) t) (d + 2) (2 + 2 / (3 * ((t : ℝ) + 1))) (1 / (((polynomialRingsDef_224 t : ℕ) : ℝ) + 1))
        (C (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t)) (mvpolyPolyPolyDef_4 d f) :=
      hC (polynomialRingsDef_792 (d + 2) t) (d + 2) (polynomialRingsDef_224 t) h2n (by omega) _ h_step_hyp_15468 _ hG
    have hSB := h_step_hyp_61280 S hS x y hxy h_nonempty_hyp_28 h_log_hyp_376
    rw [witt_subspace_eq_of_poly_lem_6, hκ, hβ] at hSB
    push_cast at hSB
    have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
      have h := abs_add_le α ((x : ℝ) / y - α)
      rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
      linarith
    have hlip := abs_le_of_poly_nat_deg_lem hfd (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f + 1)
    rw [h_eq_zero_hyp_98, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
    have h_step_hyp_13546 : |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| ≤
        (y : ℝ) ^ d * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
      rw [core_arithmetic_eq_lem_15176, abs_mul, abs_pow, abs_of_pos hY]
      exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le d)
    have h_lt_hyp_842 : (0 : ℝ) < d := by linarith
    have p1 : (0 : ℝ) < (y : ℝ) ^ d := pow_pos hY d
    have p2 : (0 : ℝ) < (d : ℝ) * coefficientNorm f := mul_pos h_lt_hyp_842 h_lt_hyp_998
    have core_arithmetic_ne_zero_lem_70 : (0 : ℝ) < (coefficientNorm f + 1) ^ d := pow_pos (by linarith) d
    have h_eq_hyp_8118 : Real.log |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| ≤ (d : ℝ) * Real.log y +
        (Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1)) + Real.log |α - x / y| := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hF0)) h_step_hyp_13546
      rw [Real.log_mul p1.ne' (mul_pos (mul_pos p2 core_arithmetic_ne_zero_lem_70) h_ne_zero_hyp_1368).ne', Real.log_mul (mul_pos p2 core_arithmetic_ne_zero_lem_70).ne' h_ne_zero_hyp_1368.ne',
        Real.log_mul p2.ne' core_arithmetic_ne_zero_lem_70.ne', Real.log_mul h_lt_hyp_842.ne' h_lt_hyp_998.ne', Real.log_pow, Real.log_pow] at this
      linarith
    have hN : (((polynomialRingsDef_792 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) ≤ (polynomialRingsDef_792 (d + 2) t : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have h_le_hyp_9416 : Real.log d + Real.log (coefficientNorm f) + (d : ℝ) * Real.log (coefficientNorm f + 1) +
        (((polynomialRingsDef_792 (d + 2) t - 1 : ℕ) : ℕ) : ℝ) * logSum S ≤ ε * Real.log y / 6 := by
      have e1 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_842
      have e2 : Real.log (coefficientNorm f + 1) ≤ 1 + Real.log (coefficientNorm f) := by
        have := Real.log_le_log (by linarith) (show coefficientNorm f + 1 ≤ 2 * coefficientNorm f by linarith)
        rw [Real.log_mul two_ne_zero h_lt_hyp_998.ne'] at this
        linarith
      have matrix_linear_eq_lem_9940 : (d : ℝ) * Real.log (coefficientNorm f + 1) ≤ d * (1 + Real.log (coefficientNorm f)) :=
        mul_le_mul_of_nonneg_left e2 h_lt_hyp_842.le
      have matrix_linear_eq_lem_662 : 12 * (d : ℝ) ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) := by
        linarith [sq_nonneg (d : ℝ), h_lt_hyp_842]
      have matrix_linear_eq_lem_8308 : 0 ≤ (8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) - 6 * ((d : ℝ) + 1)) * Real.log (coefficientNorm f) :=
        mul_nonneg (by linarith [sq_nonneg (d : ℝ), h_lt_hyp_842]) h_log_abs_hyp_6
      have core_arithmetic_eq_lem_18972 : 0 ≤ 8 * ((d : ℝ) + 6) * ((d : ℝ) + 4) * logSum S := by positivity
      have h_eq_hyp_5750 : 0 ≤ (polynomialRingsDef_792 (d + 2) t : ℝ) * Real.log (coefficientNorm f) := mul_nonneg core_arithmetic_le_lem_1142 h_log_abs_hyp_6
      have witt_subspace_eq_lem_2668 := mul_le_mul_of_nonneg_right hN hσ
      linarith
    rw [abs_of_pos hY] at hoff
    exact witt_subspace_lt_lem_124 core_arithmetic_exists_lem_828 prop_fld_734 h_mem_hyp_2864 hxh hSB hoff h_eq_hyp_8118 h_le_hyp_9416
  ·
    push_neg at h1
    have h_step_hyp_25724 : 0 < Real.log |α - x / y| := Real.log_pos h1
    have h_norm_le_hyp_172 : -(Real.log 2 + Real.log (coefficientNorm f)) - 2 * Real.log y ≤
        Real.log |α - x / y| + Real.log (∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)) := by
      by_cases h2 : |(x : ℝ)| ≤ 2 * coefficientNorm f * y
      · have := Real.log_le_log hX h2
        rw [Real.log_mul (by positivity) hY.ne', Real.log_mul two_ne_zero h_lt_hyp_998.ne'] at this
        linarith
      · push_neg at h2
        have habs : |(x : ℝ) / y| - |α| ≤ |α - x / y| := by
          rw [abs_sub_comm α]; exact abs_sub_abs_le_abs_sub _ _
        rw [abs_div, abs_of_pos hY] at habs
        have hL2 : coefficientNorm f ≤ |(x : ℝ)| / (2 * y) := by rw [le_div_iff₀ (by positivity)]; linarith
        have e : |(x : ℝ)| / y - |(x : ℝ)| / (2 * y) = |(x : ℝ)| / (2 * y) := by field_simp; ring
        have IsSumExistsPred28 : |(x : ℝ)| / (2 * y) ≤ |α - x / y| := by linarith
        have := Real.log_le_log (by positivity) IsSumExistsPred28
        rw [Real.log_div hX.ne' (by positivity), Real.log_mul two_ne_zero hY.ne'] at this
        linarith
    linarith


theorem witt_subspace_eq_lem_882 : IsPolynomialRingsEqPred1242 := witt_subspace_ne_zero_lem_144 polynomial_rings_ne_zero_lem_180 witt_subspace_ne_zero_lem_190

end Arithmetic2.Roth
