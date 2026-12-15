module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

namespace Corollaries

open Real MeasureTheory Set

private lemma convex_measure_le_lem_1988 {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    √(p + q + r) ≤ √p + √q + √r := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hr, Real.sqrt_nonneg p,
    Real.sqrt_nonneg q, Real.sqrt_nonneg r, mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q),
    mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg r),
    mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg r)]

private lemma integrable_abs_eq_lem_16 (a : ℝ) {r : ℝ} (hr : -1 < r) (u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => |t - a| ^ r) volume u v := by
  have key : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => |t - a| ^ r) volume a c := by
    intro c
    rcases le_total a c with hac | hca
    · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c - a) hr).comp_sub_right a
      simp only [zero_add, sub_add_cancel] at h
      rw [intervalIntegrable_iff] at h ⊢
      refine h.congr_fun (fun t ht => ?_) measurableSet_uIoc
      rw [uIoc_of_le hac] at ht
      simp only [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    · have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := a - c) hr).comp_sub_left a
      simp only [sub_zero, sub_sub_cancel] at h
      rw [intervalIntegrable_iff] at h ⊢
      refine h.congr_fun (fun t ht => ?_) measurableSet_uIoc
      rw [uIoc_of_ge hca] at ht
      simp only [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
  exact (key u).symm.trans (key v)

private lemma integrable_abs_eq_lem_6 (a : ℝ) {u v : ℝ} (huv : u ≤ v) :
    IntegrableOn (fun t : ℝ => (√|t - a|)⁻¹) (Icc u v) := by
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mp
    (integrable_abs_eq_lem_16 a (r := -(1 / 2)) (by norm_num) u v)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Icc
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]

private lemma norm_abs_le_lem_164 {x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {t v : ℝ} (core_arithmetic_eq_lem_15176 : 0 < v) (hfv : (v : ℂ) = 4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z))
    (htx : t ≠ x.re) (h_step_hyp_46168 : t ≠ y.re) (h_step_hyp_18114 : t ≠ z.re) :
    (√v)⁻¹ ≤ √‖(4 * (x - y) * (x - z))⁻¹‖ * (√|t - x.re|)⁻¹ +
      √‖(4 * (y - x) * (y - z))⁻¹‖ * (√|t - y.re|)⁻¹ +
      √‖(4 * (z - x) * (z - y))⁻¹‖ * (√|t - z.re|)⁻¹ := by
  have abs_sum_le_lem_246 : (v : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_eq_lem_15176.ne'
  have derivDef_58 : (t : ℂ) - x ≠ 0 := fun h => abs_sum_le_lem_246 (by rw [hfv, h]; ring)
  have matrix_exists_lem_224 : (t : ℂ) - y ≠ 0 := fun h => abs_sum_le_lem_246 (by rw [hfv, h]; ring)
  have mvpoly_poly_tot_deg_le_lem_236 : (t : ℂ) - z ≠ 0 := fun h => abs_sum_le_lem_246 (by rw [hfv, h]; ring)
  have h_ne_zero_hyp_1222 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have matrix_eq_lem_218 : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have h_ne_zero_hyp_654 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have h_ne_zero_hyp_406 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h_ne_zero_hyp_232 : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have h_ne_zero_hyp_1550 : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hsplit : (v : ℂ)⁻¹ = (4 * (x - y) * (x - z))⁻¹ / ((t : ℂ) - x) +
      (4 * (y - x) * (y - z))⁻¹ / ((t : ℂ) - y) + (4 * (z - x) * (z - y))⁻¹ / ((t : ℂ) - z) := by
    rw [hfv]
    field_simp
    ring
  have term : ∀ (w A : ℂ), (t : ℂ) - w ≠ 0 → t ≠ w.re →
      ‖A / ((t : ℂ) - w)‖ ≤ ‖A‖ / |t - w.re| := by
    intro w A hw h_step_hyp_57022
    rw [norm_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h_step_hyp_57022)) ?_
    have := Complex.abs_re_le_norm ((t : ℂ) - w)
    simpa using this
  have hnorm : v⁻¹ ≤ ‖(4 * (x - y) * (x - z))⁻¹‖ / |t - x.re| +
      ‖(4 * (y - x) * (y - z))⁻¹‖ / |t - y.re| + ‖(4 * (z - x) * (z - y))⁻¹‖ / |t - z.re| := by
    have h1 : v⁻¹ = ‖(v : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos core_arithmetic_eq_lem_15176]
    rw [h1, hsplit]
    refine (norm_add₃_le).trans ?_
    gcongr
    · exact term x _ derivDef_58 htx
    · exact term y _ matrix_exists_lem_224 h_step_hyp_46168
    · exact term z _ mvpoly_poly_tot_deg_le_lem_236 h_step_hyp_18114
  have hs : ∀ (A : ℂ) (u : ℝ), √(‖A‖ / |u|) = √‖A‖ * (√|u|)⁻¹ := by
    intro A u
    rw [Real.sqrt_div' _ (abs_nonneg u), div_eq_mul_inv]
  calc (√v)⁻¹ = √v⁻¹ := (Real.sqrt_inv v).symm
    _ ≤ √(‖(4 * (x - y) * (x - z))⁻¹‖ / |t - x.re| +
        ‖(4 * (y - x) * (y - z))⁻¹‖ / |t - y.re| +
        ‖(4 * (z - x) * (z - y))⁻¹‖ / |t - z.re|) := Real.sqrt_le_sqrt hnorm
    _ ≤ _ := by
      rw [← hs, ← hs, ← hs]
      exact convex_measure_le_lem_1988 (by positivity) (by positivity) (by positivity)

private lemma convex_measure_le_lem_2998 (W : WeierstrassCurve ℝ) : ∃ M : ℝ, 1 ≤ M ∧
    (∀ x, x ≤ -M → twoCubic W x < 0) ∧ (∀ x, M ≤ x → x ^ 3 ≤ twoCubic W x) := by
  set B := |W.b₂| + 2 * |W.b₄| + |W.b₆| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B + 1, by linarith, ?_, ?_⟩ <;> intro x hx
  all_goals
    have hx1 : 1 ≤ |x| := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have hxx : |x| ≤ x ^ 2 := by
      rw [← sq_abs]; nlinarith
    have h_prod_mem_hyp_4 : |W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆| ≤ B * x ^ 2 := by
      calc |W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆|
          ≤ |W.b₂ * x ^ 2| + |2 * W.b₄ * x| + |W.b₆| := abs_add_three _ _ _
        _ = |W.b₂| * x ^ 2 + 2 * |W.b₄| * |x| + |W.b₆| := by
          rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg x)]
        _ ≤ |W.b₂| * x ^ 2 + 2 * |W.b₄| * x ^ 2 + |W.b₆| * x ^ 2 := by
          have hx2 : 1 ≤ x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hxx (abs_nonneg W.b₄),
            mul_le_mul_of_nonneg_left hx2 (abs_nonneg W.b₆)]
        _ = B * x ^ 2 := by rw [hB]; ring
    have hr := abs_le.mp h_prod_mem_hyp_4
    unfold twoCubic
  · have hxn : x < 0 := by linarith
    have : B * x ^ 2 ≤ (-x - 1) * x ^ 2 := by nlinarith
    nlinarith
  · have : B * x ^ 2 ≤ (x - 1) * x ^ 2 := by nlinarith
    nlinarith

theorem cont_eq_lem_318 : IsIntegrableAbsNeZeroPred := by
  intro W hΔ
  have hcont : Continuous (twoCubic W) := by unfold twoCubic; fun_prop
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (√(twoCubic W x))⁻¹) volume :=
    (hcont.sqrt.measurable.inv).aestronglyMeasurable
  obtain ⟨M, hM1, hneg, hpos⟩ := convex_measure_le_lem_2998 W
  have hsub : {x : ℝ | 0 < twoCubic W x} ⊆ Icc (-M) M ∪ Ioi M := by
    intro x hx
    have : -M ≤ x := by
      by_contra h
      exact absurd (hneg x (by linarith)) (not_lt.mpr (le_of_lt hx))
    rcases le_or_gt x M with h | h
    · exact Or.inl ⟨this, h⟩
    · exact Or.inr h
  refine IntegrableOn.mono_set (IntegrableOn.union ?_ ?_) hsub
  · set P := W.twoTorsionPolynomial
    have ha : P.a ≠ 0 := by simp [P, WeierstrassCurve.twoTorsionPolynomial]
    have hsplit : (P.toPoly.map Complex.ofRealHom).Splits := IsAlgClosed.splits _
    obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp hsplit
    have hd : P.discr ≠ 0 := by
      rw [WeierstrassCurve.twoTorsionPolynomial_discr]
      exact mul_ne_zero (by norm_num) hΔ
    obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).mp hd
    have hb := Cubic.b_eq_three_roots ha h3
    have hc := Cubic.c_eq_three_roots ha h3
    have hd' := Cubic.d_eq_three_roots ha h3
    simp only [P, WeierstrassCurve.twoTorsionPolynomial, Complex.ofRealHom_eq_coe] at hb hc hd'
    push_cast at hb hc hd'
    have zmodDef_48 : ∀ t : ℝ, ((twoCubic W t : ℝ) : ℂ) =
        4 * ((t : ℂ) - x) * ((t : ℂ) - y) * ((t : ℂ) - z) := by
      intro t
      unfold twoCubic
      push_cast
      linear_combination (t : ℂ) ^ 2 * hb + (t : ℂ) * hc + hd'
    set G : ℝ → ℝ := fun t => √‖(4 * (x - y) * (x - z))⁻¹‖ * (√|t - x.re|)⁻¹ +
      √‖(4 * (y - x) * (y - z))⁻¹‖ * (√|t - y.re|)⁻¹ +
      √‖(4 * (z - x) * (z - y))⁻¹‖ * (√|t - z.re|)⁻¹ with hG
    have h_le_hyp_6800 : -M ≤ M := by linarith
    have h_mem_hyp_1506 : IntegrableOn G (Icc (-M) M) :=
      (((integrable_abs_eq_lem_6 x.re h_le_hyp_6800).const_mul _).add
        ((integrable_abs_eq_lem_6 y.re h_le_hyp_6800).const_mul _)).add
        ((integrable_abs_eq_lem_6 z.re h_le_hyp_6800).const_mul _)
    have coeff_ne_zero_of_val_lem : ∀ a : ℝ, ∀ᵐ t ∂volume, t ≠ a := by
      intro a
      rw [ae_iff]
      simp
    refine Integrable.mono' h_mem_hyp_1506 hmeas.restrict (ae_restrict_of_ae ?_)
    filter_upwards [coeff_ne_zero_of_val_lem x.re, coeff_ne_zero_of_val_lem y.re, coeff_ne_zero_of_val_lem z.re] with t htx h_step_hyp_46168 h_step_hyp_18114
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rcases le_or_gt (twoCubic W t) 0 with hle | hgt
    · rw [Real.sqrt_eq_zero'.mpr hle, inv_zero, hG]
      positivity
    · exact norm_abs_le_lem_164 hxy hxz hyz hgt (zmodDef_48 t) htx h_step_hyp_46168 h_step_hyp_18114
  · have prop_fld_1538 : 0 < M := by linarith
    refine Integrable.mono'     (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) prop_fld_1538)
      hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx3 : x ^ 3 ≤ twoCubic  W x := hpos x (le_of_lt hx)
    replace hx : 0 < x := prop_fld_1538.trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have deriv_coeff_nat_deg_le_lem_6 : x ^ (-(3 / 2) : ℝ) = (x * √x)⁻¹ := by
      rw [Real.rpow_neg hx.le,  show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : x * √x = √(x ^ 2 * x) := by
      rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [deriv_coeff_nat_deg_le_lem_6]
    refine inv_anti₀ (by positivity) ?_
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138]
    exact Real.sqrt_le_sqrt     (by nlinarith)

end Corollaries
