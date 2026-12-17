import Proofs.NumberField.NumberFieldMatrixDetEqZero5

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module aux_sym_5167.aux_sym_10058.AuxNs3314

private theorem aux_le_lem_8634 (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ aux_decl_193 F ∧ 1 ≤ logDef_110 F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logDef_110 F) ∧
      finrankExpDef F ≤ Real.exp (logDef_110 F) ∧ (1 : ℝ) ≤
          ⌈8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F⌉₊ ∧
      2 * (⌈8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F⌉₊ : ℝ) ≤ Real.exp (3 * logDef_110 F) := by
  have aux_sym_1538 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_24235 : (aux_decl_193 F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [aux_decl_193]
  have h_step_754 : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have aux_sym_7560 : (2 : ℝ) ≤ aux_decl_193 F := by rw [h_step_24235]; linarith
                                                       [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have h_step_27671 : (aux_decl_193 F : ℝ) ≤ 3 * finrank ℚ F := by rw [h_step_24235]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have h_step_38340 : 0 ≤ numberFieldFinrankLogDef_102 F := by
    unfold numberFieldFinrankLogDef_102
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : finrankExpDef F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := rfl
  have h_step_16731 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp h_step_38340
  have h_step_29192 : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ finrankExpDef F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have h_step_55639 : 2 ≤ finrankExpDef F := by nlinarith
  have h_step_28748 : Real.exp (logDef_110 F) = 3 * finrankExpDef F * Real.exp (numberFieldFinrankLogDef_102 F) := by
    unfold logDef_110
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * finrankExpDef F ≤ Real.exp (logDef_110 F) := by
    rw [h_step_28748]; nlinarith
  have hX1 : 1 ≤ logDef_110 F := by
    unfold logDef_110
    have aux_sym_10106 : 1 ≤ Real.log (3 * finrankExpDef F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have h_step_17414 : (finrank ℚ F : ℝ) ≤ Real.exp (logDef_110 F) := by nlinarith
  set x : ℝ := 8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨aux_sym_7560, hX1, h_step_17414, by linarith, hg1, ?_⟩
  have h_step_32201 : (3 * finrankExpDef F) ^ 3 ≤ Real.exp (3 * logDef_110 F) := by
    rw [show 3 * logDef_110 F = (3 : ℕ) * logDef_110 F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * finrankExpDef F := by
    rw [hx]
    have hμ0 : 0 ≤ finrankExpDef F := by linarith
    have h1 : (aux_decl_193 F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h_step_17083 : x ≤ 12 * finrankExpDef F ^ 2 := by nlinarith
  nlinarith

private theorem log_le_of_exp_lem_20 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (aux_sym_1538 : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have aux_sym_6653 : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have h_step_42921 : Real.log d ≤ X := (Real.log_le_iff_le_exp aux_sym_6653).2 hd
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have aux_sym_5406 : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) aux_sym_6653.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have h_step_43164 : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem exp_le_lem_72 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_le_lem_31 (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (aux_sym_1538 : 1 ≤ d)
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
  have h_step_54353 : 0 < X := by linarith
  have h_step_2231 : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have h_step_50614 : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have h_step_3155 : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) h_step_54353.le]
  have h_step_48615 : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have h_step_53135 : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have aux_sym_6653 : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have aux_sym_5488 : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have h_step_7046 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast exp_le_lem_72 (l + 1)
  have h_step_21241 : (8 : ℝ) ≤ Real.exp 3 := by
    have := exp_le_lem_72 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul aux_sym_5488 h_step_7046 (by positivity) (Real.exp_pos _).le) h_step_21241 (by norm_num)
      (by positivity)
  have h_step_30116 : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have h_step_2291 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [h_step_30116]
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
          mul_le_mul_of_nonneg_left h_step_2291 (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := exp_le_lem_72 (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul h_step_21241 aux_sym_5488 (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have h_step_43775 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h_step_43775]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have aux_sym_8200 : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have h_step_13788 : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) h_step_13788 (by positivity)
          (by positivity)
      have aux_sym_3753 : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          h_step_7046.trans (Real.exp_le_exp.2 (by nlinarith))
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
      exact mul_le_mul (mul_le_mul h_step_21241 hd aux_sym_6653 (by positivity)) h1 (by positivity) (by positivity)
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

private theorem exp_le_lem_353 {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem exp_le_lem_331 (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (aux_sym_1538 : 1 ≤ d)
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
  set L : ℝ := (l : ℝ) with h_step_47527
  have hL : (2 : ℝ) ≤ L := by rw [h_step_47527]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have h_step_14704 : (0 : ℝ) ≤ L := by linarith
  have h_step_54353 : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have h_step_50614 : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg h_step_14704 h_step_54353) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have h_step_3155 : X ≤ Q / 4 := by
    have := mul_nonneg h_step_54353 (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have h_step_48615 : L ≤ L * X := by nlinarith
  have h_step_53135 : 4 ≤ Q := by rw [hQ]; nlinarith
  have aux_sym_5187 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have h_step_30116 : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := exp_le_lem_72
  have aux_sym_5488 : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have h_step_21241 : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine exp_le_lem_353 ?_ (by positivity)
    rw [h_step_30116]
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
  have h_step_8052 : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have aux_sym_2961 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have h_step_1619 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have aux_sym_7472 : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have aux_sym_6589 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [h_step_30116]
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
  have h_step_5414 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have h_step_21208 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have h_step_3541 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [h_step_21208, h_step_3541, h_step_1619]
  have aux_sym_9572 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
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
      _ ≤ _ := h_step_5414
  have aux_sym_10464 : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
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
      _ ≤ _ := h_step_5414
  have aux_sym_9278 : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := h_step_5414
  linarith

theorem aux_lem_12155 : auxDef_9039 := by
  intro h_step_22894 h_step_14193 hCD aux_sym_7634 aux_sym_10283 hKC F _ _
  classical
  obtain ⟨aux_sym_7560, hX1, h_step_17414, h_step_48595, hg1, hg3⟩ := aux_le_lem_8634 F
  set l := aux_decl_193 F with hl
  set X := logDef_110 F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * aux_decl_193 F * finrank ℚ F * finrankExpDef F⌉₊ with hg
  obtain ⟨sc, c, aux_sym_9897, hfr, hwt⟩ := h_step_22894 F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have aux_sym_4939 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have h_step_41509 : 0 < G := by linarith
  obtain ⟨h_step_29025, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set h_step_9275 : ℝ := Real.exp (-(Λ / 2)) with h_step_1064
  set h_step_52923 : ℝ := Real.exp (-(Λ / 4)) with h_step_52735
  set h_step_17793 : ℝ := h_step_52923 / (5 * d * D + 1) with h_step_52392
  have hD0 : 0 < D := by positivity
  have h_step_21462 : 2 ≤ l := by exact_mod_cast aux_sym_7560
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨h_step_20202, h_step_37853⟩ := log_le_of_exp_lem_20 l X d g h_step_21462 hX1 aux_sym_1538 h_step_17414 hg1 hg3
  obtain ⟨h_step_35609, h_step_41736, h_step_25591, h_step_5508, h_step_17351⟩ := exp_le_lem_31 l X d h_step_21462 hX1 aux_sym_1538 h_step_17414
  have aux_sym_6355 := exp_le_lem_331 l X d g h_step_21462 hX1 aux_sym_1538 h_step_17414 hg1 hg3
  obtain ⟨s', h_step_53231, hs'⟩ := h_step_14193 F (fun i => aux_sym_42 sc (c i)) G D h_step_52923 aux_sym_4939 ⟨h_step_29025, b', hb, hb'⟩ h_step_20202
    (Real.exp_pos _) h_step_35609
  let S : Set F := {h | traceDef_2 (fun i => aux_sym_42 sc (c i)) h ∧
    auxDef_6774 (fun i => aux_sym_42 sc (c i)) ((s' : F) * h) h_step_17793}
  have h_step_35316 : 0 < h_step_17793 := by positivity
  obtain ⟨a, ha0, h_step_37184, haS⟩ := hCD F S D h_step_52923
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := card_sum_mem_of_finset_lem_3 (s' : F) h_step_17793 t fun x hx => ht hx
    refine hs' _ h1 (aux_lem_23861 h2 ?_)
    rw [h_step_52392, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have h_step_16636 : house ((a : 𝓞 F) : F) ≤ Real.exp A := h_step_37184.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨aux_sym_6746, htf, h_step_18885⟩ := aux_sym_7634 F a A ha0 h_step_16636
  have h_step_34477 : logDef_110 F + Real.log (2 * G) ≤ A := h_step_37853
  obtain ⟨aux_sym_1530, hti, h_step_4651⟩ := aux_sym_10283 F (fun i => aux_sym_42 sc (c i)) G a A aux_sym_4939
      ⟨h_step_29025, b', hb, hb'⟩ ha0 h_step_16636 h_step_34477
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) aux_sym_6746) aux_sym_1530
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have h_step_28482 : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have h_step_28975 : ∀ j, s (e₃ j) = aux_sym_6746 j := fun j => by simp [s, e₃]
  have h_step_7006 : ∀ j, s (e₄ j) = aux_sym_1530 j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set aux_sym_2880 : ℝ := Real.exp (200 * l * X) with h_step_14151
  have h_step_55087 : 1 ≤ aux_sym_2880 := Real.one_le_exp (by positivity)
  have h_step_45126 : ∀ i, house ((s i : 𝓞 F) : F) ≤ aux_sym_2880 := by
    have h_step_43164 : 0 ≤ (l : ℝ) * X := by positivity
    have h_step_4864 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right aux_sym_7560 (by linarith only [hX1])
    have aux_sym_10896 : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [aux_sym_7560]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (aux_sym_9897 i).1.trans (hg3.trans (Real.exp_le_exp.2 aux_sym_10896))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact h_step_53231.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [h_step_43164]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc finrankExpDef F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right h_step_48595 (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ aux_sym_2880 := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_step_4864, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [h_step_43164]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set AuxNs643 : ℝ := aux_sym_2880 ^ (l + 1 + 1 + 3 * l + (l + 1)) with h_step_30116
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, h_step_45126, ?_⟩
  have aux_sym_9176 : 0 ≤ C := by positivity
  refine of_trace_finrank_lem s sc e₁ h_step_28482 c G h_step_41509 hc b' hb hb' h_step_9275 C AuxNs643 Λ (Real.exp_pos _) aux_sym_9176
    (le_of_finset_lem_34 s aux_sym_2880 h_step_55087 h_step_45126) ?_ h_step_41736 hKC h_step_25591 h_step_5508
  intro Y ξ η h_step_25833 h_step_39752 hξ
  obtain ⟨h, h_step_28942, h_step_37103⟩ := trace_finrank_le_of_linear_map_lem s sc e₁ h_step_28482 c G h_step_41509 hc b' hb hb' Y ξ η h_step_25833 hξ
  have hnd := finrank_of_trace_linear_map_lem s sc e₁ h_step_28482 k₂ hk₂ c G h_step_41509 hc b' hb hb' h_step_29025 Y ξ η C h_step_25833 aux_sym_9176 hξ h h_step_37103
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨h_step_28942, aux_lem_23861 hnd (by
    refine le_trans ?_ h_step_17351
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul h_step_39752 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg aux_sym_9176 hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have h_step_26704 : ∀ J, |((Algebra.trace ℚ F (h * (auxDef_10582 s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * AuxNs643) := by
    intro J
    have h1 := h_step_37103 ((auxDef_10582 s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := le_of_finset_lem_34 s aux_sym_2880 h_step_55087 h_step_45126 J
    calc _ ≤ |((Algebra.trace ℚ F (h * (auxDef_10582 s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((auxDef_10582 s ∅ J : 𝓞 F) : F)| +
          |Y ((auxDef_10582 s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * AuxNs643 + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg h_step_25833 aux_sym_9176))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * AuxNs643) := by ring
  refine ⟨h, of_trace_lem_5 h fun x => ?_, h_step_37103⟩
  obtain ⟨m, hm⟩ := trace_finrank_le_of_finset_lem s sc e₁ h_step_28482 aux_sym_6746 e₃ h_step_28975 aux_sym_1530 e₄ h_step_7006 hdisj c G h_step_41509 hc b'
    hb h_step_29025 h h_step_28942 ξ (η * (1 + C * AuxNs643)) h_step_26704 a h_step_52923 hδ (2 ^ l * (Real.exp A + 2)) AuxNs643
    (Real.exp (10 * l * A)) h_step_18885 (fun J =>
        (le_of_finset_lem_34 aux_sym_6746 aux_sym_2880 h_step_55087 (fun j => h_step_28975 j ▸ h_step_45126 (e₃ j)) J).trans
      (pow_le_pow_right₀ h_step_55087 (by omega)))
    h_step_4651 x
  refine ⟨m, hm.trans (le_trans ?_ aux_sym_6355)⟩
  have h_step_45683 : η * (1 + C * AuxNs643) ≤ h_step_9275 * (1 + C * AuxNs643) :=
    mul_le_mul_of_nonneg_right h_step_39752 (by positivity)
  have h_step_37854 : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end aux_sym_5167.aux_sym_10058
