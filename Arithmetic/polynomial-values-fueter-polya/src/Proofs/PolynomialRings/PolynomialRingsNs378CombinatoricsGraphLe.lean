module
public import Proofs.PolynomialRings.PolynomialRingsNs378PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues.PolynomialRingsNs378
open MvPolynomial
open scoped Polynomial

theorem combinatorics_graph_le_lem_2542 {a κ : ℝ} (hκ : 0 < κ) (h_step_hyp_23748 : κ < a / 2) (z : ℤ × ℤ)
    (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (core_arithmetic_eq_lem_15176 : 1 ≤ (z.2 : ℝ)) :
    matrix_linear_le_lem_4 z ≤ (2 + a + κ) * z.2 := by
  have ha : 0 < a := by linarith
  have hl : (z.2 : ℝ) ^ (2 / 3 : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have h_ne_zero_hyp_608 : 0 ≤ (z.2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h1 := abs_sub_abs_le_abs_sub (z.1 : ℝ) (a * (z.2 : ℝ) ^ (2 / 3 : ℝ))
  rw [abs_of_nonneg (by positivity : 0 ≤ a * (z.2 : ℝ) ^ (2 / 3 : ℝ))] at h1
  unfold matrix_linear_le_lem_4; rw [abs_of_pos (by linarith : (0 : ℝ) < z.2)]; nlinarith

theorem polynomial_rings_le_of_abs_lem_16 {a κ Y u v : ℝ} (hκ : 0 < κ) (h_step_hyp_23748 : κ < a / 2) (hY : 1 ≤ Y)
    (h : |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ)) (hv1 : Y ^ (3 / 2 : ℝ) ≤ v)
    (matrix_linear_eq_lem_4296 : v ≤ 2 * Y ^ (3 / 2 : ℝ)) : a / 2 * Y ≤ u ∧ u ≤ 2 * (a + κ) * Y := by
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have hp : (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Y := by rw [← Real.rpow_mul h_mem_hyp_2608]; norm_num
  have hB0 : 0 ≤ Y ^ (3 / 2 : ℝ) := by positivity
  have p1 : Y ≤ v ^ (2 / 3 : ℝ) := hp ▸ Real.rpow_le_rpow hB0 hv1 (by norm_num)
  have p2 : v ^ (2 / 3 : ℝ) ≤ 2 * Y := by
    calc v ^ (2 / 3 : ℝ) ≤ (2 * Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (hB0.trans hv1) matrix_linear_eq_lem_4296 (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Y := by rw [Real.mul_rpow (by norm_num) hB0, hp]
      _ ≤ 2 * Y := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hA := abs_sub_le_iff.1 h
  have m1 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ a - κ)
  have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ a + κ)
  have abelian_heights_eq_lem_2914 := mul_nonneg (by linarith : 0 ≤ a / 2 - κ) h_mem_hyp_2608
  constructor <;> nlinarith

theorem log_height_le_of_finrank_lem_4 {f H : BinaryPolynomial} {C0 a κ c1 e1 : ℝ} (hκ : 0 < κ) (h_step_hyp_23748 : κ < a / 2) (hc1 : 1 ≤ c1)
    (h_card_hyp_78 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (hT : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (deriv_card_coeff_prop_lem : c1 < z.2) (hH : val H z ≠ 0) :
    e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)| := by
  have hv1 : (1 : ℝ) < z.2 := by linarith
  have abs_sum_le_lem_246 : (0 : ℝ) < z.2 := by linarith
  have hC : |aeval ![(z.1 : ℝ), (z.2 : ℝ)] ((pderiv 0)^[2] f)| ≤
      (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by
    have := h_card_hyp_78 z hH 2 0
    rw [polynomial_rings_eq_lem_36 ((pderiv 0)^[2] ((pderiv 1)^[0] f))] at this
    simpa using this
  have ha : 0 < a := by linarith
  have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; positivity
  have log_height_finrank_log_le_lem_8 := combinatorics_graph_le_lem_2542 hκ h_step_hyp_23748 z hz hv1.le
  have deriv_coeff_nat_deg_le_lem_6 : (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ 2 = C0 ^ 2 * matrix_linear_le_lem_4 z ^ (1 / 30 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (matrix_linear_le_lem_4 z ^ _), ← Real.rpow_mul h_step_hyp_51544]; norm_num
  have hsz' : matrix_linear_le_lem_4 z ^ (1 / 30 : ℝ) ≤ (2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) abs_sum_le_lem_246.le]
    exact Real.rpow_le_rpow h_step_hyp_51544 log_height_finrank_log_le_lem_8 (by norm_num)
  have hsplit : (z.2 : ℝ) ^ (8 / 3 : ℝ) =
      (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add abs_sum_le_lem_246, ← Real.rpow_add abs_sum_le_lem_246]; norm_num
  have h_eq_hyp_9214 : (1 + |(z.2 : ℝ)|) ^ 2 ≤ 4 * (z.2 : ℝ) ^ 2 := by rw [abs_of_pos abs_sum_le_lem_246]; nlinarith
  have key : e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) ≤
      (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)|) *
        ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    calc _ = e1 * (z.2 : ℝ) ^ (8 / 3 : ℝ) := by rw [hsplit]; ring
      _ ≤ _ := hT _ _ hz deriv_card_coeff_prop_lem
      _ ≤ _ := hC
      _ = C0 ^ 2 * matrix_linear_le_lem_4 z ^ (1 / 30 : ℝ) * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by rw [deriv_coeff_nat_deg_le_lem_6]
      _ ≤ C0 ^ 2 * ((2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ)) * (4 * (z.2 : ℝ) ^ 2) *
          |(val f z : ℝ)| := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

theorem ideal_norm_ideal_le_of_prime_spectrum_lem_52 {f : BinaryPolynomial} {ArtinGaloisNs674 a κ c1 e1 N B : ℝ} (hκ : 0 < κ) (h_step_hyp_23748 : κ < a / 2) (he1 : 0 < e1)
    (hB : 1 ≤ B) (hN : 0 ≤ N)
    (val_fld_1540 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ ArtinGaloisNs674 * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (val_fld_6406 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧
      c1 < z.2 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2) (u₀ : ℤ) :
    ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤ ArtinGaloisNs674 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := by
  classical
  set F := T.filter (fun z => z.1 = u₀)
  set V := F.image Prod.snd
  have hcard : F.card = V.card := (Finset.card_image_of_injOn fun x hx y hy h =>
    Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) h).symm
  have hV : ∀ n ∈ V, (u₀, n) ∈ T := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    have h := Finset.mem_filter.1 hz
    have hz' : z = (u₀, z.2) := Prod.ext h.2 rfl
    exact hz' ▸ h.1
  have hL : 0 < e1 * B ^ 2 := by positivity
  rw [hcard]
  rcases V.eq_empty_or_nonempty with h_diff_on_diff_hyp_40 | h_nonempty_hyp_18
  · have h0 := val_fld_1540 (slice f u₀) 1 0 (e1 * B ^ 2) N ∅ hL hN
      (fun t ht => absurd (ht.1.trans ht.2) (by norm_num)) (by simp)
    rw [h_diff_on_diff_hyp_40]; simpa using h0
  · have hlo := hT _ (hV _ (V.min'_mem h_nonempty_hyp_18))
    have hhi := hT _ (hV _ (V.max'_mem h_nonempty_hyp_18))
    simp only at hlo hhi
    apply val_fld_1540 (slice f u₀) (V.min' h_nonempty_hyp_18) (V.max' h_nonempty_hyp_18) (e1 * B ^ 2) N V hL hN
    · intro t ht
      rw [poly_deriv_eq_lem_6, mvpoly_poly_sum_eq_lem_36]
      have h_le_hyp_15048 : (0 : ℝ) ≤ (V.min' h_nonempty_hyp_18 : ℤ) := by linarith [hlo.2.2.2]
      have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := h_le_hyp_15048.trans ht.1
      have hp1 : ((V.min' h_nonempty_hyp_18 : ℤ) : ℝ) ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow h_le_hyp_15048 ht.1 (by norm_num)
      have hp2 : t ^ (2 / 3 : ℝ) ≤ ((V.max' h_nonempty_hyp_18 : ℤ) : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow matrix_linear_exists_lem_1318 ht.2 (by norm_num)
      have hA := abs_sub_le_iff.1 hlo.1
      have hB' := abs_sub_le_iff.1 hhi.1
      have h_le_hyp_5262 : 0 ≤ a - κ := by linarith
      have h_step_hyp_14344 : |(u₀ : ℝ) - a * t ^ (2 / 3 : ℝ)| ≤ κ * t ^ (2 / 3 : ℝ) := by
        have m1 := mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ a + κ)
        have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left hp2 h_le_hyp_5262
        rw [abs_sub_le_iff]; constructor <;> linarith [hA.1, hB'.2]
      have hBt : B ≤ t := hlo.2.2.2.trans ht.1
      calc e1 * B ^ 2 ≤ e1 * t ^ (2 : ℝ) := by
            rw [Real.rpow_two]; gcongr
        _ ≤ _ := val_fld_6406 _ _ h_step_hyp_14344 (hlo.2.1.trans_le ht.1)
    · intro n hn
      refine ⟨⟨Int.cast_le.2 (V.min'_le n hn), Int.cast_le.2 (V.le_max' n hn)⟩, ?_⟩
      rw [mvpoly_poly_sum_eq_lem_36]
      have := (hT _ (hV n hn)).2.2.1
      rwa [polynomial_rings_eq_lem_36] at this

theorem deriv_abs_le_of_mvpoly_poly_lem {f H G : BinaryPolynomial} {cs : ℚ} {C0 : ℝ} (hfv : pderiv 1 f = C cs * G)
    (h_card_hyp_78 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hH : val H z ≠ 0) :
    |(cs : ℝ)| * |(val G z : ℝ)| ≤
      C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| := by
  have h := h_card_hyp_78 z hH 0 1
  simp only [Function.iterate_zero, id, Function.iterate_one, zero_add, pow_zero, pow_one,
    mul_one] at h
  rw [hfv] at h
  have e : (val (C cs * G) z : ℝ) = cs * val G z := by simp [val, ev]
  rwa [e, abs_mul] at h

theorem polynomial_rings_prop_of_deriv_abs_lem {f H G : BinaryPolynomial} {cs : ℚ} {C0 a κ N Y : ℝ} (hcs : cs ≠ 0) (val_fld_5594 : 1 ≤ C0) (hκ : 0 < κ)
    (h_step_hyp_23748 : κ < a / 2) (hY : 1 ≤ Y) (hfv : pderiv 1 f = C cs * G)
    (h_card_hyp_78 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hH : val H z ≠ 0) (hfz : |(val f z : ℝ)| ≤ N) (hv1 : Y ^ (3 / 2 : ℝ) ≤ z.2)
    (matrix_linear_eq_lem_4296 : (z.2 : ℝ) ≤ 2 * Y ^ (3 / 2 : ℝ)) (h_ideal_eq_hyp_24 : N ≤ Y ^ (11 / 10 : ℝ))
    (h_eq_hyp_6070 : (C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8 ≤ Y) :
    |(val G z : ℝ)| ≤ Y ^ (9 / 4 : ℝ) := by
  set IdealClosedMatrixStruct := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  have ha : 0 < a := by linarith
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have hcs' : 0 < |(cs : ℝ)| := abs_pos.2 (by exact_mod_cast hcs)
  have h_le_hyp_3458 : 0 ≤ IdealClosedMatrixStruct := by positivity
  have h_le_hyp_14550 : IdealClosedMatrixStruct ≤ Y ^ (1 / 8 : ℝ) := by
    calc IdealClosedMatrixStruct = (IdealClosedMatrixStruct ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_3458]; norm_num
      _ ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h_eq_hyp_6070 (by norm_num)
  have hB1 : 1 ≤ Y ^ (3 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have log_height_finrank_log_le_lem_8 := combinatorics_graph_le_lem_2542 hκ h_step_hyp_23748 z hz (by linarith)
  have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; positivity
  have hu := polynomial_rings_le_of_abs_lem_16 hκ h_step_hyp_23748 hY hz hv1 matrix_linear_eq_lem_4296
  have h_step_hyp_37510 : matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ) := by
    calc matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ) * Y ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) :=
          Real.rpow_le_rpow h_step_hyp_51544 (by nlinarith) (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h_mem_hyp_2608.le]; norm_num
  have h_witt_eq_hyp_10 : 1 + |(z.1 : ℝ)| ≤ (1 + 2 * (a + κ)) * Y := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have h_abs_hyp_22 : |(cs : ℝ)| * IdealClosedMatrixStruct = C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) := by
    rw [hKG]; field_simp
  have matrix_linear_eq_lem_5150 : Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) = Y ^ (9 / 4 : ℝ) := by
    rw [show (9 / 4 : ℝ) = 1 / 8 + (1 / 40 + 1 + 11 / 10) by norm_num, Real.rpow_add h_mem_hyp_2608,
      Real.rpow_add h_mem_hyp_2608, Real.rpow_add h_mem_hyp_2608, Real.rpow_one]
  have key : |(cs : ℝ)| * |(val G z : ℝ)| ≤ |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by
    calc |(cs : ℝ)| * |(val G z : ℝ)|
        ≤ C0 * matrix_linear_le_lem_4 z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| :=
          deriv_abs_le_of_mvpoly_poly_lem hfv h_card_hyp_78 z hH
      _ ≤ C0 * ((2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ)) * ((1 + 2 * (a + κ)) * Y) *
          Y ^ (11 / 10 : ℝ) := by gcongr; exact hfz.trans h_ideal_eq_hyp_24
      _ = (|(cs : ℝ)| * IdealClosedMatrixStruct) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by rw [h_abs_hyp_22]; ring
      _ ≤ |(cs : ℝ)| * Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by gcongr
      _ = |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by rw [mul_assoc, matrix_linear_eq_lem_5150]
  exact le_of_mul_le_mul_left key hcs'

theorem card_le_of_inj_lem_8 (T : Finset (ℤ × ℤ)) (P Q : ℤ × ℤ → Prop) (M W : ℝ) (hW : 0 < W)
    (hM : 0 ≤ M) (hU : ∀ z ∈ T, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ M) (hPQ : ∀ z ∈ T, P z ∧ ¬ Q z)
    (h3 : ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ W) → (∀ i, P (z i)) → ∃ i, Q (z i)) :
    ((T.image Prod.fst).card : ℝ) ≤ 2 * (M / W + 1) := by
  classical
  apply card_le_of_abs_lem _ M W hW hM
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    exact hU z hz
  · intro x hx y hy w hw hxy hxw hyw h1 h2 h4
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have a1 := abs_sub_lt_iff.1 h1
    have a2 := abs_sub_lt_iff.1 h2
    have polynomial_rings_le_lem_1128 := abs_sub_lt_iff.1 h4
    obtain ⟨i, hi⟩ := h3 ![p, q, s]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp [(hPQ p hp).1, (hPQ q hq).1, (hPQ s hs).1])
    fin_cases i
    · exact (hPQ p hp).2 (by simpa using hi)
    · exact (hPQ q hq).2 (by simpa using hi)
    · exact (hPQ s hs).2 (by simpa using hi)

end Arithmetic2.Deduction.BinaryValues.PolynomialRingsNs378
