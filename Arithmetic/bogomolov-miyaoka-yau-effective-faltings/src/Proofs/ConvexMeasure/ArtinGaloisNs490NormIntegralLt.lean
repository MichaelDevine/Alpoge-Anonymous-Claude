import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

def IsNormIntegralLtPred (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem measurable_integral_lt_lem : ∫⁻ u, IsNormIntegralLtPred u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have matrix_linear_exists_lem_288 : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • IsNormIntegralLtPred (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have h_eq_hyp_8490 : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, IsNormIntegralLtPred, Complex.norm_polarCoord_symm,
      abs_of_pos h_eq_hyp_8490, smul_eq_mul, ← ENNReal.ofReal_mul h_eq_hyp_8490.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos h_eq_hyp_8490, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • IsNormIntegralLtPred (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT matrix_linear_exists_lem_288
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

theorem norm_le_lem_112 {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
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

theorem norm_le_lem_36 {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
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
  have h1 := norm_le_lem_112 hK ha hb hab
  have h2 := norm_le_lem_112 hK ha hc hac
  have h3 := norm_le_lem_112 hK hb hc hbc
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

def IsNormLePred14 (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem norm_sum_prod_ne_lem (u : ℂ) : 0 ≤ IsNormLePred14 u := by
  unfold IsNormLePred14; positivity

theorem norm_sum_prod_le_lem {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, IsNormLePred14 (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have h_norm_le_hyp_172 : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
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
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) h_norm_le_hyp_172)
          (by positivity)
    _ = (4 / δ) ^ 3 * IsNormLePred14 (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, IsNormLePred14]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, IsNormLePred14 (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => IsNormLePred14 (W - r i))
          (fun i _ => norm_sum_prod_ne_lem _) (Finset.mem_univ j)

def convexMeasureDef_886 : ℂ := ⟨1 / 2, √2 / 2⟩

def convexMeasureDef_542 : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def convexMeasureDef_856 (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def convexMeasureDef_634 (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def convexMeasureDef_878 (u : ℝ) : ℂ := ⟨2 * u, convexMeasureDef_856 u⟩

def convexMeasureDef_536 (u : ℝ) : ℂ := ⟨2 * u, -convexMeasureDef_856 u⟩

def convexMeasureDef_532 (u : ℝ) : ℝ := -(1 - 2 * u) + convexMeasureDef_634 u

def convexMeasureDef_258 (u : ℝ) : ℝ := -(1 - 2 * u) - convexMeasureDef_634 u

theorem convex_measure_eq_lem_4468 (W : ℂ) : (W - convexMeasureDef_886) * (W - convexMeasureDef_542) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [convexMeasureDef_886, convexMeasureDef_542, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem convex_measure_eq_lem_1690 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - convexMeasureDef_878 u) * (W - convexMeasureDef_536 u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((convexMeasureDef_856 u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, convexMeasureDef_856, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [convexMeasureDef_878, convexMeasureDef_536, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((convexMeasureDef_856 u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem convex_measure_eq_lem_4118 {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - convexMeasureDef_532 u) * (W - convexMeasureDef_258 u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((convexMeasureDef_634 u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, convexMeasureDef_634, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [convexMeasureDef_532, convexMeasureDef_258]
  push_cast
  linear_combination -hn

theorem convex_measure_eq_lem_6378 {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (mvpolyPolyAbsDef (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - convexMeasureDef_886) * (W - convexMeasureDef_542)) *
      ((W - convexMeasureDef_878 (1 / ((t : ℝ) + 1))) * (W - convexMeasureDef_536 (1 / ((t : ℝ) + 1)))) *
      ((W - convexMeasureDef_532 (1 / ((t : ℝ) + 1))) * (W - convexMeasureDef_258 (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [convex_measure_eq_lem_4468, convex_measure_eq_lem_1690 hu0 (by linarith), convex_measure_eq_lem_4118 hu0 hu1]
  have coeff_ne_zero_of_val_lem : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [mvpolyPolyAbsDef, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def IsNormSumNePred (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, IsNormLePred14 (W - ![x, convexMeasureDef_886, convexMeasureDef_542, (convexMeasureDef_258 u : ℂ)] j)

theorem norm_le_lem_282 (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, convexMeasureDef_886, convexMeasureDef_542, (d : ℂ)] i -
      ![x, convexMeasureDef_886, convexMeasureDef_542, (d : ℂ)] j‖ := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have core_arithmetic_eq_of_has_deriv_lem : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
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
    | (apply core_arithmetic_eq_of_has_deriv_lem_2; simp [convexMeasureDef_886, convexMeasureDef_542]; first | (left; linarith) | (right; linarith))
    | (apply core_arithmetic_eq_of_has_deriv_lem; simp [convexMeasureDef_886, convexMeasureDef_542]; first | (left; linarith) | (right; linarith))

theorem norm_le_lem_776 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖convexMeasureDef_878 u‖ ≤ 2 * ‖convexMeasureDef_878 u - convexMeasureDef_536 u‖ ∧
    ‖convexMeasureDef_878 u‖ ≤ 2 * ‖convexMeasureDef_878 u - (convexMeasureDef_532 u : ℂ)‖ ∧
    ‖convexMeasureDef_536 u‖ ≤ 2 * ‖convexMeasureDef_536 u - (convexMeasureDef_532 u : ℂ)‖ ∧
    -1 / 4 ≤ convexMeasureDef_532 u ∧ convexMeasureDef_532 u ≤ 0 ∧ convexMeasureDef_258 u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have polynomial_rings_eq_lem_496 : 0 ≤ convexMeasureDef_856 u := Real.sqrt_nonneg _
  have hb2 : convexMeasureDef_856 u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ convexMeasureDef_856 u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have core_arithmetic_le_lem_1142 : 0 ≤ convexMeasureDef_634 u := Real.sqrt_nonneg _
  have hn2 : convexMeasureDef_634 u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : convexMeasureDef_634 u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ convexMeasureDef_634 u := by nlinarith
  have hA : ‖convexMeasureDef_878 u‖ ≤ 2 * convexMeasureDef_856 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [convexMeasureDef_878]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg polynomial_rings_eq_lem_496]; linarith
  have hB : ‖convexMeasureDef_536 u‖ ≤ 2 * convexMeasureDef_856 u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [convexMeasureDef_536]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg polynomial_rings_eq_lem_496]; linarith
  have hAB : 2 * convexMeasureDef_856 u ≤ ‖convexMeasureDef_878 u - convexMeasureDef_536 u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, convexMeasureDef_878, convexMeasureDef_536]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : convexMeasureDef_856 u ≤ ‖convexMeasureDef_878 u - (convexMeasureDef_532 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, convexMeasureDef_878, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : convexMeasureDef_856 u ≤ ‖convexMeasureDef_536 u - (convexMeasureDef_532 u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, convexMeasureDef_536, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [convexMeasureDef_532]; linarith
  · simp only [convexMeasureDef_532]; linarith
  · simp only [convexMeasureDef_258]; linarith

theorem norm_ne_lem_8 (u : ℝ) (x W : ℂ) : 0 ≤ IsNormSumNePred u x W :=
  Finset.sum_nonneg fun _ _ => norm_sum_prod_ne_lem _

theorem norm_le_lem_722 {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ convexMeasureDef_886) (h2 : W ≠ convexMeasureDef_542) (ha : W ≠ convexMeasureDef_878 u)
    (hb : W ≠ convexMeasureDef_536 u) (hc : W ≠ (convexMeasureDef_532 u : ℂ)) (hd : W ≠ (convexMeasureDef_258 u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - convexMeasureDef_886‖ * ‖W - convexMeasureDef_542‖) *
      (‖W - convexMeasureDef_878 u‖ * ‖W - convexMeasureDef_536 u‖) *
      (‖W - (convexMeasureDef_532 u : ℂ)‖ * ‖W - (convexMeasureDef_258 u : ℂ)‖))) ≤
    18432 * (IsNormSumNePred u (convexMeasureDef_878 u) W + IsNormSumNePred u (convexMeasureDef_536 u) W +
      IsNormSumNePred u (convexMeasureDef_532 u) W) := by
  obtain ⟨hab, hac, hbc, hc1, norm_le_lem_26, core_arithmetic_eq_lem_3242, hr1, norm_le_lem_480⟩ := norm_le_lem_776 hu0 hu1
  have PolynomialRingsNs1298 := norm_le_lem_36 (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, convexMeasureDef_886, convexMeasureDef_542, (convexMeasureDef_258 u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * IsNormSumNePred u x W := by
    intro x hx1 hx2 hx
    refine norm_sum_prod_le_lem _ (by norm_num) (by norm_num)
      (norm_le_lem_282 x _ hx1 hx2 core_arithmetic_eq_lem_3242) ?_
    intro i; fin_cases i <;> simpa
  have CoreArithmeticNs1898 := four (convexMeasureDef_878 u) (by simp [convexMeasureDef_878]; linarith)
    (by simp [convexMeasureDef_878]; linarith) ha
  have CoreArithmeticNs2796 := four (convexMeasureDef_536 u) (by simp [convexMeasureDef_536]; linarith)
    (by simp [convexMeasureDef_536]; linarith) hb
  have MatrixLinearNs1762 := four (convexMeasureDef_532 u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at CoreArithmeticNs1898 CoreArithmeticNs2796 MatrixLinearNs1762
  have MatrixLinearNs2200 : 0 ≤ IsNormSumNePred u (convexMeasureDef_878 u) W :=
    Finset.sum_nonneg fun j _ => norm_sum_prod_ne_lem _
  have MatrixLinearNs1520 : 0 ≤ IsNormSumNePred u (convexMeasureDef_536 u) W :=
    Finset.sum_nonneg fun j _ => norm_sum_prod_ne_lem _
  have Sc : 0 ≤ IsNormSumNePred u (convexMeasureDef_532 u) W :=
    Finset.sum_nonneg fun j _ => norm_sum_prod_ne_lem _
  have n1 : 0 < ‖W - convexMeasureDef_886‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have polynomial_rings_not_lem_24 : 0 < ‖W - convexMeasureDef_542‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have sum_le_lem_288 : 0 < ‖W - convexMeasureDef_878 u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - convexMeasureDef_536 u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have core_arithmetic_le_lem_4224 : 0 < ‖W - (convexMeasureDef_532 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (convexMeasureDef_258 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - convexMeasureDef_886‖ * ‖W - convexMeasureDef_542‖) *
        (‖W - convexMeasureDef_878 u‖ * ‖W - convexMeasureDef_536 u‖) *
        (‖W - (convexMeasureDef_532 u : ℂ)‖ * ‖W - (convexMeasureDef_258 u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - convexMeasureDef_878 u‖ * ‖W - convexMeasureDef_536 u‖ * ‖W - (convexMeasureDef_532 u : ℂ)‖) *
        (1 / (4 * (‖W - convexMeasureDef_886‖ * ‖W - convexMeasureDef_542‖ * ‖W - (convexMeasureDef_258 u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - convexMeasureDef_878 u‖ + 1 / ‖W - convexMeasureDef_536 u‖ +
          2 / ‖W - (convexMeasureDef_532 u : ℂ)‖)) *
        (1 / (4 * (‖W - convexMeasureDef_886‖ * ‖W - convexMeasureDef_542‖ * ‖W - (convexMeasureDef_258 u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right PolynomialRingsNs1298 (by positivity)
    _ = (9 / 4) * (1 / ‖W - convexMeasureDef_878 u‖ * (1 / ‖W - convexMeasureDef_886‖) *
          (1 / ‖W - convexMeasureDef_542‖) * (1 / ‖W - (convexMeasureDef_258 u : ℂ)‖) +
        1 / ‖W - convexMeasureDef_536 u‖ * (1 / ‖W - convexMeasureDef_886‖) *
          (1 / ‖W - convexMeasureDef_542‖) * (1 / ‖W - (convexMeasureDef_258 u : ℂ)‖) +
        2 * (1 / ‖W - (convexMeasureDef_532 u : ℂ)‖ * (1 / ‖W - convexMeasureDef_886‖) *
          (1 / ‖W - convexMeasureDef_542‖) * (1 / ‖W - (convexMeasureDef_258 u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (IsNormSumNePred u (convexMeasureDef_878 u) W + IsNormSumNePred u (convexMeasureDef_536 u) W +
        IsNormSumNePred u (convexMeasureDef_532 u) W) := by
        norm_num at CoreArithmeticNs1898 CoreArithmeticNs2796 MatrixLinearNs1762 ⊢
        nlinarith

theorem measurable_eq_lem_176 : Measurable IsNormIntegralLtPred := by
  unfold IsNormIntegralLtPred; fun_prop

theorem convex_measure_eq_lem_5098 (z q : ℂ) :
    IsNormIntegralLtPred (z - (1 - q)) = ENNReal.ofReal (IsNormLePred14 ((1 - z) - q)) := by
  unfold IsNormIntegralLtPred IsNormLePred14
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem sum_integral_eq_lem_6 (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, IsNormIntegralLtPred (z - (1 - P j)) = 4 * ∫⁻ u, IsNormIntegralLtPred u := by
  rw [lintegral_finsetSum (f := fun j z => IsNormIntegralLtPred (z - (1 - P j))) _
    (fun j _ => measurable_eq_lem_176.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self IsNormIntegralLtPred]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sum_eq_lem_1412 (u : ℝ) (x z : ℂ) :
    ∑ j, IsNormIntegralLtPred (z - (1 - ![x, convexMeasureDef_886, convexMeasureDef_542, (convexMeasureDef_258 u : ℂ)] j)) =
      ENNReal.ofReal (IsNormSumNePred u x (1 - z)) := by
  rw [IsNormSumNePred, ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_sum_prod_ne_lem _)]
  simp only [convex_measure_eq_lem_5098]

theorem integral_exists_lem_6 : IsWittSubspaceExistsPred252 := by
  obtain ⟨κ, h_le_hyp_5262, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, IsNormIntegralLtPred u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measurable_integral_lt_lem.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - convexMeasureDef_886, 1 - convexMeasureDef_542, 1 - convexMeasureDef_878 u, 1 - convexMeasureDef_536 u,
      1 - (convexMeasureDef_532 u : ℂ), 1 - (convexMeasureDef_258 u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(mvpolyPolyAbsDef (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, IsNormIntegralLtPred (z - (1 - ![convexMeasureDef_878 u, convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j)) +
         ∑ j, IsNormIntegralLtPred (z - (1 - ![convexMeasureDef_536 u, convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j)) +
         ∑ j, IsNormIntegralLtPred (z - (1 - ![(convexMeasureDef_532 u : ℂ), convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, norm_abs_le_lem_50, surjDef_24, zc, sum_prop_of_coeff_lem⟩ := hz
    have abelianHeightsDef_260 : 1 - z ≠ convexMeasureDef_886 := fun h => matrix_linear_mem_lem_1776 (by rw [← h]; ring)
    have complexAnalyticDef_38 : 1 - z ≠ convexMeasureDef_542 := fun h => matrix_linear_ne_zero_lem_38 (by rw [← h]; ring)
    have coreArithmeticDef_1110 : 1 - z ≠ convexMeasureDef_878 u := fun h => norm_abs_le_lem_50 (by rw [← h]; ring)
    have IsFinrankHasSumSumExistsPred : 1 - z ≠ convexMeasureDef_536 u := fun h => surjDef_24 (by rw [← h]; ring)
    have cont_eq_lem_72 : 1 - z ≠ (convexMeasureDef_532 u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (convexMeasureDef_258 u : ℂ) := fun h => sum_prop_of_coeff_lem (by rw [← h]; ring)
    have R := norm_le_lem_722 hu0 hu1 abelianHeightsDef_260 complexAnalyticDef_38 coreArithmeticDef_1110 IsFinrankHasSumSumExistsPred cont_eq_lem_72 wd
    have e := convex_measure_eq_lem_6378 ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [sum_eq_lem_1412, sum_eq_lem_1412, sum_eq_lem_1412,
      ← ENNReal.ofReal_add (norm_ne_lem_8 _ _ _) (norm_ne_lem_8 _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (norm_ne_lem_8 _ _ _) (norm_ne_lem_8 _ _ _))
        (norm_ne_lem_8 _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - convexMeasureDef_886‖ := norm_pos_iff.2 (sub_ne_zero.2 abelianHeightsDef_260)
    have polynomial_rings_not_lem_24 : 0 < ‖1 - z - convexMeasureDef_542‖ := norm_pos_iff.2 (sub_ne_zero.2 complexAnalyticDef_38)
    have sum_le_lem_288 : 0 < ‖1 - z - convexMeasureDef_878 u‖ := norm_pos_iff.2 (sub_ne_zero.2 coreArithmeticDef_1110)
    have nb : 0 < ‖1 - z - convexMeasureDef_536 u‖ := norm_pos_iff.2 (sub_ne_zero.2 IsFinrankHasSumSumExistsPred)
    have core_arithmetic_le_lem_4224 : 0 < ‖1 - z - (convexMeasureDef_532 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 cont_eq_lem_72)
    have nd : 0 < ‖1 - z - (convexMeasureDef_258 u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have core_arithmetic_eq_lem_4152 : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, core_arithmetic_eq_lem_4152, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 polynomial_rings_not_lem_24))
        (mul_pos sum_le_lem_288 nb)) (mul_pos core_arithmetic_le_lem_4224 nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, core_arithmetic_eq_lem_4152, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - convexMeasureDef_886‖ * ‖1 - z - convexMeasureDef_542‖) *
          (‖1 - z - convexMeasureDef_878 u‖ * ‖1 - z - convexMeasureDef_536 u‖) *
          (‖1 - z - (convexMeasureDef_532 u : ℂ)‖ * ‖1 - z - (convexMeasureDef_258 u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - convexMeasureDef_886‖ * ‖1 - z - convexMeasureDef_542‖) *
          (‖1 - z - convexMeasureDef_878 u‖ * ‖1 - z - convexMeasureDef_536 u‖) *
          (‖1 - z - (convexMeasureDef_532 u : ℂ)‖ * ‖1 - z - (convexMeasureDef_258 u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (IsNormSumNePred u (convexMeasureDef_878 u) (1 - z) +
            IsNormSumNePred u (convexMeasureDef_536 u) (1 - z) +
            IsNormSumNePred u (convexMeasureDef_532 u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (IsNormSumNePred u (convexMeasureDef_878 u) (1 - z) +
            IsNormSumNePred u (convexMeasureDef_536 u) (1 - z) +
            IsNormSumNePred u (convexMeasureDef_532 u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, IsNormIntegralLtPred (z - (1 - ![x, convexMeasureDef_886, convexMeasureDef_542, (convexMeasureDef_258 u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => measurable_eq_lem_176.comp (measurable_id.sub_const _)
  unfold mass_2
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(mvpolyPolyAbsDef (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, IsNormIntegralLtPred (z - (1 - ![convexMeasureDef_878 u, convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j)) +
         ∑ j, IsNormIntegralLtPred (z - (1 - ![convexMeasureDef_536 u, convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j)) +
         ∑ j, IsNormIntegralLtPred (z - (1 - ![(convexMeasureDef_532 u : ℂ), convexMeasureDef_886, convexMeasureDef_542,
            (convexMeasureDef_258 u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), sum_integral_eq_lem_6, sum_integral_eq_lem_6, sum_integral_eq_lem_6, hκ,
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

end Arithmetic2.MilnorWood.ArtinGaloisNs490
