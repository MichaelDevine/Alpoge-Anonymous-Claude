import Proofs.Measure.MeasurableMeasureIntegral49

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

def complexNormEnnrealDef (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem integral_lt_lem : ∫⁻ u, complexNormEnnrealDef u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have aux_sym_2202 : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • complexNormEnnrealDef (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have h_step_48525 : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, complexNormEnnrealDef, Complex.norm_polarCoord_symm,
      abs_of_pos h_step_48525, smul_eq_mul, ← ENNReal.ofReal_mul h_step_48525.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos h_step_48525, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • complexNormEnnrealDef (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT aux_sym_2202
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem norm_le_of_complex_lem_18 {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem norm_le_of_complex_lem_4 {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := norm_le_of_complex_lem_18 hK ha hb hab
  have h2 := norm_le_of_complex_lem_18 hK ha hc hac
  have h3 := norm_le_of_complex_lem_18 hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def complexNormDef_13 (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem le_of_complex_lem_91 (u : ℂ) : 0 ≤ complexNormDef_13 u := by
  unfold complexNormDef_13; positivity

theorem norm_sum_le_of_complex_lem_12 {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, complexNormDef_13 (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have h_step_54295 : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) h_step_54295)
          (by positivity)
    _ = (4 / δ) ^ 3 * complexNormDef_13 (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, complexNormDef_13]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, complexNormDef_13 (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => complexNormDef_13 (W - r i))
          (fun i _ => le_of_complex_lem_91 _) (Finset.mem_univ j)

def complexDef_640 : ℂ := ⟨1 / 2, √2 / 2⟩

def complexDef_397 : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def auxDef_13451 (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def auxDef_9858 (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def complexDef_635 (u : ℝ) : ℂ := ⟨2 * u, auxDef_13451 u⟩

def complexDef_392 (u : ℝ) : ℂ := ⟨2 * u, -auxDef_13451 u⟩

def aux_sym_6731 (u : ℝ) : ℝ := -(1 - 2 * u) + auxDef_9858 u

def aux_sym_3144 (u : ℝ) : ℝ := -(1 - 2 * u) - auxDef_9858 u

theorem eq_of_complex_lem_650 (W : ℂ) : (W - complexDef_640) * (W - complexDef_397) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [complexDef_640, complexDef_397, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem eq_of_complex_lem_226 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - complexDef_635 u) * (W - complexDef_392 u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((auxDef_13451 u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, auxDef_13451, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [complexDef_635, complexDef_392, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((auxDef_13451 u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem eq_of_complex_lem_581 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - aux_sym_6731 u) * (W - aux_sym_3144 u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((auxDef_9858 u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, auxDef_9858, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [aux_sym_6731, aux_sym_3144]
  push_cast
  linear_combination -hn

theorem complex_eval_eq_lem_3 {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (aux_sym_104 (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - complexDef_640) * (W - complexDef_397)) *
      ((W - complexDef_635 (1 / ((t : ℝ) + 1))) * (W - complexDef_392 (1 / ((t : ℝ) + 1)))) *
      ((W - aux_sym_6731 (1 / ((t : ℝ) + 1))) * (W - aux_sym_3144 (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [eq_of_complex_lem_650, eq_of_complex_lem_226 hu0 (by linarith), eq_of_complex_lem_581 hu0 hu1]
  have aux_sym_8036 : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [aux_sym_104, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def complexSumDef_16 (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, complexNormDef_13 (W - ![x, complexDef_640, complexDef_397, (aux_sym_3144 u : ℂ)] j)

theorem complex_norm_le_lem_36 (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, complexDef_640, complexDef_397, (d : ℂ)] i -
      ![x, complexDef_640, complexDef_397, (d : ℂ)] j‖ := by
  have aux_sym_8919 : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have aux_sym_6739 : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply aux_sym_8919; simp [complexDef_640, complexDef_397]; first | (left; linarith) | (right; linarith))
    | (apply aux_sym_6739; simp [complexDef_640, complexDef_397]; first | (left; linarith) | (right; linarith))

theorem complex_norm_le_lem_101 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖complexDef_635 u‖ ≤ 2 * ‖complexDef_635 u - complexDef_392 u‖ ∧
    ‖complexDef_635 u‖ ≤ 2 * ‖complexDef_635 u - (aux_sym_6731 u : ℂ)‖ ∧
    ‖complexDef_392 u‖ ≤ 2 * ‖complexDef_392 u - (aux_sym_6731 u : ℂ)‖ ∧
    -1 / 4 ≤ aux_sym_6731 u ∧ aux_sym_6731 u ≤ 0 ∧ aux_sym_3144 u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have aux_sym_989 : 0 ≤ auxDef_13451 u := Real.sqrt_nonneg _
  have hb2 : auxDef_13451 u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ auxDef_13451 u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have aux_sym_1930 : 0 ≤ auxDef_9858 u := Real.sqrt_nonneg _
  have hn2 : auxDef_9858 u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : auxDef_9858 u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ auxDef_9858 u := by nlinarith
  have hA : ‖complexDef_635 u‖ ≤ 2 * auxDef_13451 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complexDef_635]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg aux_sym_989]; linarith
  have hB : ‖complexDef_392 u‖ ≤ 2 * auxDef_13451 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complexDef_392]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg aux_sym_989]; linarith
  have hAB : 2 * auxDef_13451 u ≤ ‖complexDef_635 u - complexDef_392 u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complexDef_635, complexDef_392]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : auxDef_13451 u ≤ ‖complexDef_635 u - (aux_sym_6731 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complexDef_635, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : auxDef_13451 u ≤ ‖complexDef_392 u - (aux_sym_6731 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complexDef_392, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [aux_sym_6731]; linarith
  · simp only [aux_sym_6731]; linarith
  · simp only [aux_sym_3144]; linarith

theorem le_of_complex_lem_111 (u : ℝ) (x W : ℂ) : 0 ≤ complexSumDef_16 u x W :=
  Finset.sum_nonneg fun _ _ => le_of_complex_lem_91 _

theorem complex_norm_le_lem_90 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ complexDef_640) (h2 : W ≠ complexDef_397) (ha : W ≠ complexDef_635 u)
    (hb : W ≠ complexDef_392 u) (hc : W ≠ (aux_sym_6731 u : ℂ)) (hd : W ≠ (aux_sym_3144 u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - complexDef_640‖ * ‖W - complexDef_397‖) *
      (‖W - complexDef_635 u‖ * ‖W - complexDef_392 u‖) *
      (‖W - (aux_sym_6731 u : ℂ)‖ * ‖W - (aux_sym_3144 u : ℂ)‖))) ≤
    18432 * (complexSumDef_16 u (complexDef_635 u) W + complexSumDef_16 u (complexDef_392 u) W +
      complexSumDef_16 u (aux_sym_6731 u) W) := by
  obtain ⟨hab, hac, hbc, hc1, aux_sym_514, aux_sym_1538, hr1, aux_sym_4352⟩ := complex_norm_le_lem_101 hu0 hu1
  have aux_sym_5953 := norm_le_of_complex_lem_4 (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, complexDef_640, complexDef_397, (aux_sym_3144 u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * complexSumDef_16 u x W := by
    intro x hx1 hx2 hx
    refine norm_sum_le_of_complex_lem_12 _ (by norm_num) (by norm_num)
      (complex_norm_le_lem_36 x _ hx1 hx2 aux_sym_1538) ?_
    intro i; fin_cases i <;> simpa
  have aux_sym_4940 := four (complexDef_635 u) (by simp [complexDef_635]; linarith)
    (by simp [complexDef_635]; linarith) ha
  have aux_sym_7528 := four (complexDef_392 u) (by simp [complexDef_392]; linarith)
    (by simp [complexDef_392]; linarith) hb
  have aux_sym_6941 := four (aux_sym_6731 u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at aux_sym_4940 aux_sym_7528 aux_sym_6941
  have aux_sym_8460 : 0 ≤ complexSumDef_16 u (complexDef_635 u) W :=
    Finset.sum_nonneg fun j _ => le_of_complex_lem_91 _
  have aux_sym_5898 : 0 ≤ complexSumDef_16 u (complexDef_392 u) W :=
    Finset.sum_nonneg fun j _ => le_of_complex_lem_91 _
  have Sc : 0 ≤ complexSumDef_16 u (aux_sym_6731 u) W :=
    Finset.sum_nonneg fun j _ => le_of_complex_lem_91 _
  have n1 : 0 < ‖W - complexDef_640‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have aux_sym_6544 : 0 < ‖W - complexDef_397‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have aux_sym_2268 : 0 < ‖W - complexDef_635 u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - complexDef_392 u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have aux_sym_6833 : 0 < ‖W - (aux_sym_6731 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (aux_sym_3144 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - complexDef_640‖ * ‖W - complexDef_397‖) *
        (‖W - complexDef_635 u‖ * ‖W - complexDef_392 u‖) *
        (‖W - (aux_sym_6731 u : ℂ)‖ * ‖W - (aux_sym_3144 u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - complexDef_635 u‖ * ‖W - complexDef_392 u‖ * ‖W - (aux_sym_6731 u : ℂ)‖) *
        (1 / (4 * (‖W - complexDef_640‖ * ‖W - complexDef_397‖ * ‖W - (aux_sym_3144 u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - complexDef_635 u‖ + 1 / ‖W - complexDef_392 u‖ +
          2 / ‖W - (aux_sym_6731 u : ℂ)‖)) *
        (1 / (4 * (‖W - complexDef_640‖ * ‖W - complexDef_397‖ * ‖W - (aux_sym_3144 u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right aux_sym_5953 (by positivity)
    _ = (9 / 4) * (1 / ‖W - complexDef_635 u‖ * (1 / ‖W - complexDef_640‖) *
          (1 / ‖W - complexDef_397‖) * (1 / ‖W - (aux_sym_3144 u : ℂ)‖) +
        1 / ‖W - complexDef_392 u‖ * (1 / ‖W - complexDef_640‖) *
          (1 / ‖W - complexDef_397‖) * (1 / ‖W - (aux_sym_3144 u : ℂ)‖) +
        2 * (1 / ‖W - (aux_sym_6731 u : ℂ)‖ * (1 / ‖W - complexDef_640‖) *
          (1 / ‖W - complexDef_397‖) * (1 / ‖W - (aux_sym_3144 u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (complexSumDef_16 u (complexDef_635 u) W + complexSumDef_16 u (complexDef_392 u) W +
        complexSumDef_16 u (aux_sym_6731 u) W) := by
        norm_num at aux_sym_4940 aux_sym_7528 aux_sym_6941 ⊢
        nlinarith

theorem measurable_lem_120 : Measurable complexNormEnnrealDef := by
  unfold complexNormEnnrealDef; fun_prop

theorem ennreal_eq_of_complex_lem_2 (z q : ℂ) :
    complexNormEnnrealDef (z - (1 - q)) = ENNReal.ofReal (complexNormDef_13 ((1 - z) - q)) := by
  unfold complexNormEnnrealDef complexNormDef_13
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem integral_sum_eq_of_complex_lem (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, complexNormEnnrealDef (z - (1 - P j)) = 4 * ∫⁻ u, complexNormEnnrealDef u := by
  rw [lintegral_finsetSum (f := fun j z => complexNormEnnrealDef (z - (1 - P j))) _
    (fun j _ => measurable_lem_120.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self complexNormEnnrealDef]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem complex_ennreal_lem (u : ℝ) (x z : ℂ) :
    ∑ j, complexNormEnnrealDef (z - (1 - ![x, complexDef_640, complexDef_397, (aux_sym_3144 u : ℂ)] j)) =
      ENNReal.ofReal (complexSumDef_16 u x (1 - z)) := by
  rw [complexSumDef_16, ENNReal.ofReal_sum_of_nonneg (fun j _ => le_of_complex_lem_91 _)]
  simp only [ennreal_eq_of_complex_lem_2]

theorem aux_lem_31520 : complexDef_503 := by
  obtain ⟨κ, h_step_18868, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, complexNormEnnrealDef u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal integral_lt_lem.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - complexDef_640, 1 - complexDef_397, 1 - complexDef_635 u, 1 - complexDef_392 u,
      1 - (aux_sym_6731 u : ℂ), 1 - (aux_sym_3144 u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(aux_sym_104 (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, complexNormEnnrealDef (z - (1 - ![complexDef_635 u, complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j)) +
         ∑ j, complexNormEnnrealDef (z - (1 - ![complexDef_392 u, complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j)) +
         ∑ j, complexNormEnnrealDef (z - (1 - ![(aux_sym_6731 u : ℂ), complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_3384, aux_sym_10669, zc, aux_sym_1289⟩ := hz
    have aux_sym_3055 : 1 - z ≠ complexDef_640 := fun h => aux_sym_7014 (by rw [← h]; ring)
    have aux_sym_2416 : 1 - z ≠ complexDef_397 := fun h => aux_sym_619 (by rw [← h]; ring)
    have aux_sym_4203 : 1 - z ≠ complexDef_635 u := fun h => aux_sym_3384 (by rw [← h]; ring)
    have aux_sym_9191 : 1 - z ≠ complexDef_392 u := fun h => aux_sym_10669 (by rw [← h]; ring)
    have aux_sym_1733 : 1 - z ≠ (aux_sym_6731 u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (aux_sym_3144 u : ℂ) := fun h => aux_sym_1289 (by rw [← h]; ring)
    have R := complex_norm_le_lem_90 hu0 hu1 aux_sym_3055 aux_sym_2416 aux_sym_4203 aux_sym_9191 aux_sym_1733 wd
    have e := complex_eval_eq_lem_3 ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [complex_ennreal_lem, complex_ennreal_lem, complex_ennreal_lem,
      ← ENNReal.ofReal_add (le_of_complex_lem_111 _ _ _) (le_of_complex_lem_111 _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (le_of_complex_lem_111 _ _ _) (le_of_complex_lem_111 _ _ _))
        (le_of_complex_lem_111 _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - complexDef_640‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_3055)
    have aux_sym_6544 : 0 < ‖1 - z - complexDef_397‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_2416)
    have aux_sym_2268 : 0 < ‖1 - z - complexDef_635 u‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_4203)
    have nb : 0 < ‖1 - z - complexDef_392 u‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_9191)
    have aux_sym_6833 : 0 < ‖1 - z - (aux_sym_6731 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 aux_sym_1733)
    have nd : 0 < ‖1 - z - (aux_sym_3144 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have aux_sym_1982 : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, aux_sym_1982, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 aux_sym_6544))
        (mul_pos aux_sym_2268 nb)) (mul_pos aux_sym_6833 nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, aux_sym_1982, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - complexDef_640‖ * ‖1 - z - complexDef_397‖) *
          (‖1 - z - complexDef_635 u‖ * ‖1 - z - complexDef_392 u‖) *
          (‖1 - z - (aux_sym_6731 u : ℂ)‖ * ‖1 - z - (aux_sym_3144 u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - complexDef_640‖ * ‖1 - z - complexDef_397‖) *
          (‖1 - z - complexDef_635 u‖ * ‖1 - z - complexDef_392 u‖) *
          (‖1 - z - (aux_sym_6731 u : ℂ)‖ * ‖1 - z - (aux_sym_3144 u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (complexSumDef_16 u (complexDef_635 u) (1 - z) +
            complexSumDef_16 u (complexDef_392 u) (1 - z) +
            complexSumDef_16 u (aux_sym_6731 u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (complexSumDef_16 u (complexDef_635 u) (1 - z) +
            complexSumDef_16 u (complexDef_392 u) (1 - z) +
            complexSumDef_16 u (aux_sym_6731 u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, complexNormEnnrealDef (z - (1 - ![x, complexDef_640, complexDef_397, (aux_sym_3144 u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => measurable_lem_120.comp (measurable_id.sub_const _)
  unfold aux_sym_127
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(aux_sym_104 (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, complexNormEnnrealDef (z - (1 - ![complexDef_635 u, complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j)) +
         ∑ j, complexNormEnnrealDef (z - (1 - ![complexDef_392 u, complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j)) +
         ∑ j, complexNormEnnrealDef (z - (1 - ![(aux_sym_6731 u : ℂ), complexDef_640, complexDef_397,
            (aux_sym_3144 u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), integral_sum_eq_of_complex_lem, integral_sum_eq_of_complex_lem, integral_sum_eq_of_complex_lem, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end aux_sym_5167.aux_sym_7962.AuxNs1254
