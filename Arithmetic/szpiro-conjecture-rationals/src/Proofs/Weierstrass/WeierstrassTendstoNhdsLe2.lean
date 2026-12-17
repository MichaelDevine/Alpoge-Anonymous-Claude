module
public import Proofs.Weierstrass.WeierstrassFilterLog

@[expose] public section

namespace AuxNs3019

open Filter Topology WeierstrassCurve

private theorem le_of_weierstrass_lem_17 (hA : auxDef_4639)
    {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := hA a b ha
  refine ⟨C, fun Q ↦ ?_⟩
  match Q with
  | 0 =>
    have h0 : ∀ V : WeierstrassCurve ℚ, (0 : V.toAffine.Point).naiveHeight = 0 := fun V ↦ by
      rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
      simp
    rw [map_zero, h0, h0, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hC 0)
  | .some x y h =>
    obtain ⟨y', h', hxy⟩ := he x y h
    rw [hxy, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Affine.Point.xRep_some]
    simpa using hC x

private theorem eq_of_weierstrass_lem_17 (hL : tendstoNhdsFilterDef_2) (hA : auxDef_4639)
    {W : WeierstrassCurve ℚ} {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0)
    (e : W.toAffine.Point ≃+ auxDef_2138 A B) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (weierstrassDef_71 A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    weierstrassFilterDef_2 P = filterDef_7 (e P) := by
  obtain ⟨C, hC⟩ := le_of_weierstrass_lem_17 hA e ha he
  have hlim := hL A B hD (e P)
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_step_54523 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_step_54523
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  have hP : Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (𝓝 (filterDef_7 (e P))) := by
    simpa using hlim.sub hdiff
  exact hP.limUnder_eq

private theorem log_le_lem_852 {A B : ℤ} (hD : aux_sym_2112 A B ≠ 0) :
    Real.log |(aux_sym_2112 A B : ℝ)| ≤ Real.log 31 + logDef_64 A B := by
  have hpos : (0 : ℝ) < |(aux_sym_2112 A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have aux_sym_7333 : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : (|A| : ℝ) ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hbound : |(aux_sym_2112 A B : ℝ)| ≤ 31 * M := by
    simp only [aux_sym_2112, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num [Int.cast_abs]
      _ ≤ 31 * M := by linarith
  calc Real.log |(aux_sym_2112 A B : ℝ)| ≤ Real.log (31 * M) := Real.log_le_log hpos hbound
    _ = Real.log 31 + logDef_64 A B := by
        rw [Real.log_mul (by norm_num) aux_sym_7333.ne']
        rfl

private theorem log_le_lem_118 (A B : ℤ) : Real.log 2 ≤ logDef_64 A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

theorem aux_lem_16740 : auxDef_1507 := by
  intro h_step_35765 h_step_41842 h_step_30793 h_step_43811
  obtain ⟨c, hc, hLc⟩ := h_step_35765
  obtain ⟨C₀, hC₀⟩ := h_step_41842
  set K : ℝ := Real.log 31 + max C₀ 0
  have h_step_11388 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := add_nonneg (Real.log_nonneg (by norm_num)) (le_max_right _ _)
  set D : ℝ := 1 + K / Real.log 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨c / D, div_pos hc hD0, fun W hΔ aux_sym_2099 P hP ↦ ?_⟩
  obtain ⟨A, B, hdisc, h_step_23599, h_step_36972, e, a, b, ha, he⟩ := hC₀ W hΔ aux_sym_2099
  rw [eq_of_weierstrass_lem_17 h_step_30793.1 h_step_43811 hdisc e ha he P]
  have hnt : ¬ IsOfFinAddOrder (e P) := by
    intro h
    apply hP
    simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
  have aux_sym_8976 := hLc A B hdisc h_step_23599 (e P) hnt
  have aux_sym_5952 := log_le_lem_118 A B
  have h_step_35628 : 0 < logDef_64 A B := h_step_11388.trans_le aux_sym_5952
  have h_step_28644 : Real.log |(W.Δ : ℝ)| ≤ D * logDef_64 A B := by
    have h1 := log_le_lem_852 hdisc
    have h2 : K ≤ K / Real.log 2 * logDef_64 A B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_step_11388]
      exact mul_le_mul_of_nonneg_left aux_sym_5952 hK0
    have h3 : C₀ ≤ max C₀ 0 := le_max_left _ _
    rw [hD]
    nlinarith
  calc c / D * Real.log |(W.Δ : ℝ)| ≤ c / D * (D * logDef_64 A B) :=
        mul_le_mul_of_nonneg_left h_step_28644 (div_pos hc hD0).le
    _ = c * logDef_64 A B := by field_simp
    _ ≤ filterDef_7 (e P) := aux_sym_8976

end AuxNs3019
