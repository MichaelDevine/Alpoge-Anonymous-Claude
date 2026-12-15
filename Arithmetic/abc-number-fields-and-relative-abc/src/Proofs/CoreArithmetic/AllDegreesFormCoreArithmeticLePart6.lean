import Proofs.TorusFourier.TorusFourierNs16SumEqZeroPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module Arithmetic2.AllDegreesForm.TorusFourierNs16

private theorem core_arithmetic_le_lem_5508 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ zmod_eq_of_measurable_lem F ∧ 1 ≤ logDef_62 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logDef_62 F) ∧
      finrankExpDef_4 F ≤ Real.exp (logDef_62 F) ∧ (1 : ℝ) ≤
          ⌈8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F⌉₊ ∧
      2 * (⌈8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F⌉₊ : ℝ) ≤ Real.exp (3 * logDef_62 F) := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_hyp_27402 : (zmod_eq_of_measurable_lem F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [zmod_eq_of_measurable_lem]
  have h_finrank_le_hyp : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (2 : ℝ) ≤ zmod_eq_of_measurable_lem F := by rw [h_step_hyp_27402]; linarith
                                                                                                   [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have h_log_le_hyp_540 : (zmod_eq_of_measurable_lem F : ℝ) ≤ 3 * finrank ℚ F := by rw [h_step_hyp_27402]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have h_le_hyp_10736 : 0 ≤ discrFinrankLogDef_4 F := by
    unfold discrFinrankLogDef_4
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExpDef_4 F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) := rfl
  have h_le_hyp_4608 : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp h_le_hyp_10736
  have h_finrank_hyp_26 : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExpDef_4 F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have h_le_hyp_15306 : 2 ≤ finrankExpDef_4 F := by nlinarith
  have h_exp_hyp_80 : Real.exp (logDef_62 F) = 3 * finrankExpDef_4 F * Real.exp (discrFinrankLogDef_4 F) := by
    unfold logDef_62
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExpDef_4 F ≤ Real.exp (logDef_62 F) := by
    rw [h_exp_hyp_80]; nlinarith
  have hX1 : 1 ≤ logDef_62 F := by
    unfold logDef_62
    have core_arithmetic_eq_lem_23628 : 1 ≤ Real.log (3 * finrankExpDef_4 F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have h_step_hyp_19662 : (finrank ℚ F : ℝ) ≤ Real.exp (logDef_62 F) := by nlinarith
  set x : ℝ := 8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, hX1, h_step_hyp_19662, by linarith, hg1, ?_⟩
  have h_step_hyp_36490 : (3 * finrankExpDef_4 F) ^ 3 ≤ Real.exp (3 * logDef_62 F) := by
    rw [show 3 * logDef_62 F = (3 : ℕ) * logDef_62 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExpDef_4 F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExpDef_4 F := by linarith
    have h1 : (zmod_eq_of_measurable_lem F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h_le_hyp_4710 : x ≤ 12 * finrankExpDef_4 F ^ 2 := by nlinarith
  nlinarith

private theorem log_le_of_exp_lem_30 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have core_arithmetic_exists_lem_828 : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have h_diff_hyp_84 : Real.log d ≤ X := (Real.log_le_iff_le_exp core_arithmetic_exists_lem_828).2 hd
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have deriv_coeff_nat_deg_le_lem_6 : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) core_arithmetic_exists_lem_828.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h_diff_on_diff_hyp_36 : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem exp_exists_lem_6 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_le_lem_72 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h_step_hyp_61424 : 0 < X := by linarith
  have h_lt_hyp_74 : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have h_le_hyp_13994 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have h_le_hyp_896 : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) h_step_hyp_61424.le]
  have h_finrank_hyp_62 : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have h_le_hyp_14684 : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have has_deriv_eq_lem_62 : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have h_ne_zero_hyp_236 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast exp_exists_lem_6 (l + 1)
  have h_dvd_hyp_98 : (8 : ℝ) ≤ Real.exp 3 := by
    have := exp_exists_lem_6 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul has_deriv_eq_lem_62 h_ne_zero_hyp_236 (by positivity) (Real.exp_pos _).le) h_dvd_hyp_98 (by norm_num)
      (by positivity)
  have h_exp_hyp_84 : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have h_step_hyp_2656 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [h_exp_hyp_84]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left h_step_hyp_2656 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := exp_exists_lem_6 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h_dvd_hyp_98 has_deriv_eq_lem_62 (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have h_exp_hyp_138 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h_exp_hyp_138]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have mvpoly_poly_tot_deg_le_lem_206 : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have h_step_hyp_15620 : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) h_step_hyp_15620 (by positivity)
          (by positivity)
      have matrix_linear_le_lem_796 : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          h_ne_zero_hyp_236.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul h_dvd_hyp_98 hd core_arithmetic_exists_lem_828 (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem exp_le_lem_678 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem exp_prop_lem_22 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with h_log_abs_hyp_20
  have hL : (2 : ℝ) ≤ L := by rw [h_log_abs_hyp_20]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have h_le_hyp_4022 : (0 : ℝ) ≤ L := by linarith
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have h_le_hyp_13994 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg h_le_hyp_4022 h_step_hyp_61424) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have h_le_hyp_896 : X ≤ Q / 4 := by
    have := mul_nonneg h_step_hyp_61424 (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have h_finrank_hyp_62 : L ≤ L * X := by nlinarith
  have h_le_hyp_14684 : 4 ≤ Q := by rw [hQ]; nlinarith
  have matrix_linear_eq_lem_6442 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have h_exp_hyp_84 : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := exp_exists_lem_6
  have has_deriv_eq_lem_62 : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h_dvd_hyp_98 : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine exp_le_lem_678 ?_ (by positivity)
    rw [h_exp_hyp_84]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have h_eq_hyp_1388 : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have val_fld_1682 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have h_exp_hyp_4 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have core_arithmetic_prop_lem_2620 : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have core_arithmetic_eq_lem_15176 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [h_exp_hyp_84]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have h_eq_hyp_914 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have h_le_hyp_5894 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have h_exp_hyp_10 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [h_le_hyp_5894, h_exp_hyp_10, h_exp_hyp_4]
  have val_fld_5822 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_eq_hyp_914
  have val_fld_6406 : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_eq_hyp_914
  have val_fld_5644 : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_eq_hyp_914
  linarith

theorem core_arithmetic_eq_lem_9400 : IsMvpolyPolyIdealEqPred26 := by
  intro h_step_hyp_25900 h_step_hyp_16080 hCD cardDef_78 convexMeasureDef_844 hKC F _ _
  classical
  obtain ⟨polynomial_rings_mem_of_mvpoly_poly_lem_170, hX1, h_step_hyp_19662, h_ne_zero_hyp_1816, hg1, hg3⟩ := core_arithmetic_le_lem_5508 F
  set l := zmod_eq_of_measurable_lem F with hl
  set X := logDef_62 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * zmod_eq_of_measurable_lem F * finrank ℚ F * finrankExpDef_4 F⌉₊ with hg
  obtain ⟨sc, c, mvpoly_poly_supp_mem_lem_114, hfr, hwt⟩ := h_step_hyp_25900 F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have val_fld_2938 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  obtain ⟨h_tendsto_hyp_68, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set h_step_hyp_10558 : ℝ := Real.exp (-(Λ / 2)) with h_step_hyp_1248
  set h_step_hyp_59818 : ℝ := Real.exp (-(Λ / 4)) with h_le_hyp_14570
  set h_step_hyp_20110 : ℝ := h_step_hyp_59818 / (5 * d * D + 1) with h_le_hyp_14482
  have hD0 : 0 < D := by positivity
  have h_le_hyp_5980 : 2 ≤ l := by exact_mod_cast polynomial_rings_mem_of_mvpoly_poly_lem_170
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨h_step_hyp_22834, h_step_hyp_42868⟩ := log_le_of_exp_lem_30 l X d g h_le_hyp_5980 hX1 core_arithmetic_eq_lem_3242 h_step_hyp_19662 hg1 hg3
  obtain ⟨h_step_hyp_40346, h_step_hyp_47216, h_le_hyp_7142, h_step_hyp_6306, h_step_hyp_19590⟩ := exp_le_lem_72 l X d h_le_hyp_5980 hX1 core_arithmetic_eq_lem_3242 h_step_hyp_19662
  have prop_fld_1328 := exp_prop_lem_22 l X d g h_le_hyp_5980 hX1 core_arithmetic_eq_lem_3242 h_step_hyp_19662 hg1 hg3
  obtain ⟨s', h_log_height_finrank_le_hyp_4, hs'⟩ := h_step_hyp_16080 F (fun i => value_2 sc (c i)) G D h_step_hyp_59818 val_fld_2938 ⟨h_tendsto_hyp_68, b', hb, hb'⟩ h_step_hyp_22834
    (Real.exp_pos _) h_step_hyp_40346
  let S : Set F := {h | IsWittSubspaceExistsPred106 (fun i => value_2 sc (c i)) h ∧
    IsFinrankExistsPred82 (fun i => value_2 sc (c i)) ((s' : F) * h) h_step_hyp_20110}
  have h_lt_hyp_1452 : 0 < h_step_hyp_20110 := by positivity
  obtain ⟨a, ha0, h_mem_hyp_2864, haS⟩ := hCD F S D h_step_hyp_59818
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := card_sum_mem_lem_8 (s' : F) h_step_hyp_20110 t fun x hx => ht hx
    refine hs' _ h1 (matrix_linear_prop_lem_1804 h2 ?_)
    rw [h_le_hyp_14482, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have h_step_hyp_18832 : house ((a : 𝓞 F) : F) ≤ Real.exp A := h_mem_hyp_2864.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨matrix_linear_eq_zero_of_norm_lem_2, htf, h_step_hyp_21370⟩ := cardDef_78 F a A ha0 h_step_hyp_18832
  have h_log_hyp_334 : logDef_62 F + Real.log (2 * G) ≤ A := h_step_hyp_42868
  obtain ⟨convexMeasureDef_126, hti, h_step_hyp_5294⟩ := convexMeasureDef_844 F (fun i => value_2 sc (c i)) G a A val_fld_2938
      ⟨h_tendsto_hyp_68, b', hb, hb'⟩ ha0 h_step_hyp_18832 h_log_hyp_334
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) matrix_linear_eq_zero_of_norm_lem_2) convexMeasureDef_126
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have h_step_hyp_32310 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have h_step_hyp_32874 : ∀ j, s (e₃ j) = matrix_linear_eq_zero_of_norm_lem_2 j := fun j => by simp [s, e₃]
  have h_step_hyp_7976 : ∀ j, s (e₄ j) = convexMeasureDef_126 j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set MatrixLinearNs796 : ℝ := Real.exp (200 * l * X) with h_le_hyp_3870
  have h_le_hyp_15156 : 1 ≤ MatrixLinearNs796 := Real.one_le_exp (by positivity)
  have h_coeff_eq_hyp_48 : ∀ i, house ((s i : 𝓞 F) : F) ≤ MatrixLinearNs796 := by
    have h_diff_on_diff_hyp_36 : 0 ≤ (l : ℝ) * X := by positivity
    have h_log_le_hyp_104 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (by linarith only [hX1])
    have matrix_linear_eq_lem_13958 : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [polynomial_rings_mem_of_mvpoly_poly_lem_170]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (mvpoly_poly_supp_mem_lem_114 i).1.trans (hg3.trans (Real.exp_le_exp.2 matrix_linear_eq_lem_13958))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact h_log_height_finrank_le_hyp_4.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [h_diff_on_diff_hyp_36]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExpDef_4 F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right h_ne_zero_hyp_1816 (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ MatrixLinearNs796 := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_log_le_hyp_104, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_diff_on_diff_hyp_36]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set MatrixLinearNs206 : ℝ := MatrixLinearNs796 ^ (l + 1 + 1 + 3 * l + (l + 1)) with h_exp_hyp_84
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, h_coeff_eq_hyp_48, ?_⟩
  have val_fld_5594 : 0 ≤ C := by positivity
  refine torus_fourier_prop_of_finrank_abs_lem_2 s sc e₁ h_step_hyp_32310 c G h_ne_zero_hyp_1506 hc b' hb hb' h_step_hyp_10558 C MatrixLinearNs206 Λ (Real.exp_pos _) val_fld_5594
    (matrix_linear_le_lem_656 s MatrixLinearNs796 h_le_hyp_15156 h_coeff_eq_hyp_48) ?_ h_step_hyp_47216 hKC h_le_hyp_7142 h_step_hyp_6306
  intro Y ξ η h_lt_hyp_1032 h_le_hyp_11104 hξ
  obtain ⟨h, h_step_hyp_32836, h_le_hyp_10410⟩ := matrix_linear_prop_of_finrank_abs_lem s sc e₁ h_step_hyp_32310 c G h_ne_zero_hyp_1506 hc b' hb hb' Y ξ η h_lt_hyp_1032 hξ
  have hnd := matrix_linear_prop_of_finrank_abs_lem_2 s sc e₁ h_step_hyp_32310 k₂ hk₂ c G h_ne_zero_hyp_1506 hc b' hb hb' h_tendsto_hyp_68 Y ξ η C h_lt_hyp_1032 val_fld_5594 hξ h h_le_hyp_10410
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨h_step_hyp_32836, matrix_linear_prop_lem_1804 hnd (by
    refine le_trans ?_ h_step_hyp_19590
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul h_le_hyp_11104 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg val_fld_5594 hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have h_step_hyp_30254 : ∀ J, |((Algebra.trace ℚ F (h * (absProdMatrixDef s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * MatrixLinearNs206) := by
    intro J
    have h1 := h_le_hyp_10410 ((absProdMatrixDef s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := matrix_linear_le_lem_656 s MatrixLinearNs796 h_le_hyp_15156 h_coeff_eq_hyp_48 J
    calc _ ≤ |((Algebra.trace ℚ F (h * (absProdMatrixDef s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((absProdMatrixDef s ∅ J : 𝓞 F) : F)| +
          |Y ((absProdMatrixDef s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * MatrixLinearNs206 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg h_lt_hyp_1032 val_fld_5594))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * MatrixLinearNs206) := by ring
  refine ⟨h, matrix_linear_prop_of_abs_lem_24 h fun x => ?_, h_le_hyp_10410⟩
  obtain ⟨m, hm⟩ := torus_fourier_prop_of_finrank_abs_lem s sc e₁ h_step_hyp_32310 matrix_linear_eq_zero_of_norm_lem_2 e₃ h_step_hyp_32874 convexMeasureDef_126 e₄ h_step_hyp_7976 hdisj c G h_ne_zero_hyp_1506 hc b'
    hb h_tendsto_hyp_68 h h_step_hyp_32836 ξ (η * (1 + C * MatrixLinearNs206)) h_step_hyp_30254 a h_step_hyp_59818 hδ (2 ^ l * (Real.exp A + 2)) MatrixLinearNs206
    (Real.exp (10 * l * A)) h_step_hyp_21370 (fun J =>
        (matrix_linear_le_lem_656 matrix_linear_eq_zero_of_norm_lem_2 MatrixLinearNs796 h_le_hyp_15156 (fun j => h_step_hyp_32874 j ▸ h_coeff_eq_hyp_48 (e₃ j)) J).trans
      (pow_le_pow_right₀ h_le_hyp_15156 (by omega)))
    h_step_hyp_5294 x
  refine ⟨m, hm.trans (le_trans ?_ prop_fld_1328)⟩
  have h_step_hyp_51588 : η * (1 + C * MatrixLinearNs206) ≤ h_step_hyp_10558 * (1 + C * MatrixLinearNs206) :=
    mul_le_mul_of_nonneg_right h_le_hyp_11104 (by positivity)
  have h_ne_zero_hyp_1368 : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end Arithmetic2.AllDegreesForm
