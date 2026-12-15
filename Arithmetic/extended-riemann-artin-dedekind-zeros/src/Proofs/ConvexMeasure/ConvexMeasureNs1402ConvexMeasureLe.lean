module

public import Proofs.ConvexMeasure.ConvexMeasureNs1846ZmodEqPred18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_3500 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {x x' : w.A.M.F}
    (hx : w.ConvexMeasureNs14 x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.ConvexMeasureNs14 x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.ConvexMeasureNs2124 (ConvexMeasureNs1482.tendstoDef sc 5 / 4) fun P => dist x x' ≤ dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') + 2 * ConvexMeasureNs1482.tendstoDef sc 3 := by
  classical
  set T := sc.T with h_step_hyp_60652
  set G := sc.G with h_step_hyp_17858
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set matrix_linear_eq_lem_9940 := ConvexMeasureNs1482.tendstoDef sc 3 with h_step_hyp_50606
  set matrix_linear_eq_lem_8308 := ConvexMeasureNs1482.tendstoDef sc 5 with h_step_hyp_62486
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : T ≤ G := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_318 : T ≠ 0 := val_fld_2864.ne'
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_4510 : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have h_step_hyp_14068 : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h_ne_zero_hyp_1506.le
  have h_step_hyp_35234 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (h_step_hyp_4510.trans h_step_hyp_47444) h_ne_zero_hyp_1506.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have h_nonempty_hyp_44 : S ≠ 0 := hS0.ne'
  have h_le_hyp_13786 : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have prop_fld_1244 : 0 < δ := div_pos one_pos (pow_pos val_fld_2864 2)
  have h_mem_hyp_3950 : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos val_fld_2864 2) val_fld_2864]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ val_fld_2864 (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have h_step_hyp_39660 : T = Real.exp L := (Real.exp_log val_fld_2864).symm
  have val_fld_2330 : 5000 ≤ L := by
    have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ T := mvpoly_poly_supp_mem_lem_114.1
    have h_step_hyp_48100 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) val_fld_5458
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_eq_hyp_1590 : matrix_linear_eq_lem_9940 = Real.exp (L * (-(1 / 27))) := by
    rw [h_step_hyp_50606]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos val_fld_2864]
    norm_num
    all_goals exact hL.symm
  have h_le_hyp_5278 : matrix_linear_eq_lem_8308 = Real.exp (L * (-(1 / 243))) := by
    rw [h_step_hyp_62486]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos val_fld_2864]
    norm_num
    all_goals exact hL.symm
  have h_lt_hyp_254 : 0 < matrix_linear_eq_lem_9940 := by rw [h_eq_hyp_1590]; exact Real.exp_pos _
  have h_step_hyp_8504 : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← h_step_hyp_39660, one_div]
  have h_le_hyp_13198 : 1 / T ≤ matrix_linear_eq_lem_9940 := by
    rw [h_step_hyp_8504, h_eq_hyp_1590]; exact Real.exp_le_exp.2 (by linarith)
  have h_eq_hyp_1090 : 0 < 1 / T := div_pos one_pos val_fld_2864
  have h_le_hyp_8550 : 1 / T ≤ matrix_linear_eq_lem_8308 := by
    rw [h_step_hyp_8504, h_le_hyp_5278]; exact Real.exp_le_exp.2 (by linarith)
  have h_norm_lt_hyp_22 : 16 / T ≤ matrix_linear_eq_lem_9940 := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_eq_hyp_6070 : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, h_step_hyp_8504]; ring
    rw [h', h_eq_hyp_1590, hsplit]
    exact mul_le_mul_of_nonneg_left h_eq_hyp_6070 (Real.exp_pos _).le
  set K : ℝ := matrix_linear_eq_lem_9940 ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos h_lt_hyp_254 2) (by linarith)
  have h_step_hyp_26470 : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.polynomial_rings_lt_lem_40]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.tot_deg_le_lem_36
      rw [le_div_iff₀ val_fld_2864] at this
      linarith
    nlinarith
  have h_le_hyp_9626 : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) h_step_hyp_26470 20).trans sc.prop_fld_1558
  have h_le_hyp_6862 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) h_le_hyp_9626
  have h_step_hyp_34028 : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ matrix_linear_eq_lem_8308 / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 h_le_hyp_6862)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg h_step_hyp_14068 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ h_step_hyp_14068 h_step_hyp_35234 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have h_le_hyp_11772 : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have val_fld_6406 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le h_le_hyp_13786 2).trans (le_of_eq (by ring))
    have val_fld_5570 : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [h_le_hyp_11772]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : 10 ^ 5 * G ^ 18 ≤ matrix_linear_eq_lem_8308 / 4 * (K * sc.ω.Λ) := by
      have heq : matrix_linear_eq_lem_8308 / 4 * (K * sc.ω.Λ) = matrix_linear_eq_lem_8308 * matrix_linear_eq_lem_9940 ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have h_le_hyp_3396 : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_13692 17)
      have h_le_hyp_12298 : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right h_le_hyp_3396 h_le_hyp_12298
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ matrix_linear_eq_lem_8308 * matrix_linear_eq_lem_9940 ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ matrix_linear_eq_lem_8308 * matrix_linear_eq_lem_9940 ^ 2 :=
            mul_le_mul h_le_hyp_8550 (pow_le_pow_left₀ h_eq_hyp_1090.le h_le_hyp_13198 2) (by positivity)
              (h_eq_hyp_1090.le.trans h_le_hyp_8550)
          exact mul_le_mul h1 h_le_hyp_9626 (by positivity) (mul_nonneg (h_eq_hyp_1090.le.trans h_le_hyp_8550) (sq_nonneg _))
    have h_le_hyp_4290 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_step_hyp_56812⟩ := w.card_le_lem_90 hx hx' prop_fld_1244 hRS hRS
  refine (h_step_hyp_56812 sc.ω K hK0).mono sc.ω h_step_hyp_34028 fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have h_step_hyp_25354 : 8 * S * K = (matrix_linear_eq_lem_9940 / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [h_step_hyp_25354] at hP2
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) := dist_nonneg
  have hc0 : 0 ≤ matrix_linear_eq_lem_9940 / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) + matrix_linear_eq_lem_9940 / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) + matrix_linear_eq_lem_9940 / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.core_arithmetic_le_of_prime_lem_46 P y x
  have norm_le_lem_480 := w.core_arithmetic_le_of_prime_lem_46 P z x'
  have h4 := dist_triangle4 x y z x'
  have h_step_hyp_35472 := dist_triangle4 (w.A.primeDef_126 P y) (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') (w.A.primeDef_126 P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.primeDef_126 P x') (w.A.primeDef_126 P z) = dist (w.A.primeDef_126 P z) (w.A.primeDef_126 P x') := dist_comm _ _
  have core_arithmetic_le_lem_2850 : 2 / T = 2 * (1 / T) := by ring
  have core_arithmetic_le_lem_6274 : 16 / T = 16 * (1 / T) := by ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1402
