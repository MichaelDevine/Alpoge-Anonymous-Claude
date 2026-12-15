module
public import Proofs.AbelianHeights.CorollariesAbelianHeights656

@[expose] public section

namespace Corollaries

open Filter Topology WeierstrassCurve

private theorem abs_le_lem_1550 (hA : IsLogHeightAbsExistsPred)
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

private theorem abelian_heights_eq_lem_566 (hL : IsTendstoNeZeroPred) (hA : IsLogHeightAbsExistsPred)
    {W : WeierstrassCurve ℚ} {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    (e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (abelianHeightsDef_798 A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    abelianHeightsDef_656 P = logHeightDef_4 (e P) := by
  obtain ⟨C, hC⟩ := abs_le_lem_1550 hA e ha he
  have hlim := hL A B hD (e P)
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_eq_hyp_9550 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_eq_hyp_9550
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  have hP : Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop
      (𝓝 (logHeightDef_4 (e P))) := by
    simpa using hlim.sub hdiff
  exact hP.limUnder_eq

private theorem log_abs_le_lem_192 {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) :
    Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ Real.log 31 + logAbsDef A B := by
  have hpos : (0 : ℝ) < |(wittSubspaceDef_222 A B : ℝ)| := abs_pos.mpr (by exact_mod_cast hD)
  set M : ℝ := max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2
  have prop_fld_1538 : (0 : ℝ) < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : (|A| : ℝ) ^ 3 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : (B : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hbound : |(wittSubspaceDef_222 A B : ℝ)| ≤ 31 * M := by
    simp only [wittSubspaceDef_222, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc |4 * (A : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2| ≤ |4 * (A : ℝ) ^ 3| + |27 * (B : ℝ) ^ 2| :=
          abs_add_le _ _
      _ = 4 * (|A| : ℝ) ^ 3 + 27 * (B : ℝ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (B : ℝ))]
          norm_num [Int.cast_abs]
      _ ≤ 31 * M := by linarith
  calc Real.log |(wittSubspaceDef_222 A B : ℝ)| ≤ Real.log (31 * M) := Real.log_le_log hpos hbound
    _ = Real.log 31 + logAbsDef A B := by
        rw [Real.log_mul (by norm_num) prop_fld_1538.ne']
        rfl

private theorem log_le_lem_234 (A B : ℤ) : Real.log 2 ≤ logAbsDef A B :=
  Real.log_le_log (by norm_num) (le_max_right _ _)

theorem abelian_heights_eq_lem_1634 : IsAbelianHeightsEqPred116 := by
  intro h_step_hyp_40504 h_step_hyp_47336 h_step_hyp_34926 h_step_hyp_49488
  obtain ⟨c, hc, hLc⟩ := h_step_hyp_40504
  obtain ⟨C₀, hC₀⟩ := h_step_hyp_47336
  set K : ℝ := Real.log 31 + max C₀ 0
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ K := add_nonneg (Real.log_nonneg (by norm_num)) (le_max_right _ _)
  set D : ℝ := 1 + K / Real.log 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨c / D, div_pos hc hD0, fun W hΔ artin_galois_exists_of_submodule_matrix_lem P hP ↦ ?_⟩
  obtain ⟨A, B, hdisc, h_step_hyp_26672, h_step_hyp_41896, e, a, b, ha, he⟩ := hC₀ W hΔ artin_galois_exists_of_submodule_matrix_lem
  rw [abelian_heights_eq_lem_566 h_step_hyp_34926.1 h_step_hyp_49488 hdisc e ha he P]
  have hnt : ¬ IsOfFinAddOrder (e P) := by
    intro h
    apply hP
    simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hLc A B hdisc h_step_hyp_26672 (e P) hnt
  have matrix_eq_zero_lem_168 := log_le_lem_234 A B
  have h_lt_hyp_1466 : 0 < logAbsDef A B := h_log_eq_hyp_6.trans_le matrix_eq_zero_lem_168
  have h_step_hyp_32494 : Real.log |(W.Δ : ℝ)| ≤ D * logAbsDef A B := by
    have h1 := log_abs_le_lem_192 hdisc
    have h2 : K ≤ K / Real.log 2 * logAbsDef A B := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_log_eq_hyp_6]
      exact mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 hK0
    have h3 : C₀ ≤ max C₀ 0 := le_max_left _ _
    rw [hD]
    nlinarith
  calc c / D * Real.log |(W.Δ : ℝ)| ≤ c / D * (D * logAbsDef A B) :=
        mul_le_mul_of_nonneg_left h_step_hyp_32494 (div_pos hc hD0).le
    _ = c * logAbsDef A B := by field_simp
    _ ≤ logHeightDef_4 (e P) := polynomial_rings_le_of_mvpoly_poly_lem_152

end Corollaries
