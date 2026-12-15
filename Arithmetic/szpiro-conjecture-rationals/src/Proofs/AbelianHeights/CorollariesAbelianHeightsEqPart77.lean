module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart112
import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart15
import Proofs.AbelianHeights.CorollariesAbelianHeights142Part2
import Proofs.AbelianHeights.CorollariesLogHeightLePart3

@[expose] public section

namespace Corollaries

open Filter Topology WeierstrassCurve

private lemma abelian_heights_eq_lem_1938 (W : WeierstrassCurve ℚ) {u : ℚ} (hu : u ≠ 0)
    {A B : ℤ} (hA : -27 * W.c₄ = u ^ 4 * A) (hB : -54 * W.c₆ = u ^ 6 * B) :
    ∃ C : VariableChange ℚ, C • W = abelianHeightsDef_798 A B := by
  have core_arithmetic_eq_lem_23628 : u / 6 ≠ 0 := div_ne_zero hu (by norm_num)
  refine ⟨⟨Units.mk0 (u / 6) core_arithmetic_eq_lem_23628, -W.b₂ / 12, -W.a₁ / 2, -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2⟩, ?_⟩
  have hc₄ : W.c₄ = -(u ^ 4 * A) / 27 := by linear_combination (-1 / 27 : ℚ) * hA
  have h_ne_zero_hyp_1800 : W.c₆ = -(u ^ 6 * B) / 54 := by linear_combination (-1 / 54 : ℚ) * hB
  have e₄ : W.a₄ - -W.a₁ / 2 * W.a₃ + 2 * (-W.b₂ / 12) * W.a₂ -
      (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 + -W.b₂ / 12 * (-W.a₁ / 2)) * W.a₁ +
      3 * (-W.b₂ / 12) ^ 2 - 2 * (-W.a₁ / 2) * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) = -W.c₄ / 48 := by
    simp only [c₄, b₂, b₄]; ring
  have e₆ : W.a₆ + -W.b₂ / 12 * W.a₄ + (-W.b₂ / 12) ^ 2 * W.a₂ + (-W.b₂ / 12) ^ 3 -
      -(W.a₃ + -W.b₂ / 12 * W.a₁) / 2 * W.a₃ - (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) ^ 2 -
      -W.b₂ / 12 * (-(W.a₃ + -W.b₂ / 12 * W.a₁) / 2) * W.a₁ = -W.c₆ / 864 := by
    simp only [c₆, b₂, b₄, b₆]; ring
  ext
  · simp only [variableChange_a₁, abelianHeightsDef_798]; ring
  · simp only [variableChange_a₂, abelianHeightsDef_798, b₂]; ring
  · simp only [variableChange_a₃, abelianHeightsDef_798]; ring
  · simp only [variableChange_a₄, abelianHeightsDef_798, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₄, hc₄]; field_simp; ring
  · simp only [variableChange_a₆, abelianHeightsDef_798, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [e₆, h_ne_zero_hyp_1800]; field_simp; ring

private lemma abelian_heights_eq_lem_1972 (W : WeierstrassCurve ℚ) (hΔ : W.Δ ≠ 0) :
    ∃ A B : ℤ, wittSubspaceDef_222 A B ≠ 0 ∧ IsPrimeDvdPred4 A B ∧
      ∃ C : VariableChange ℚ, C • W = abelianHeightsDef_798 A B := by
  set h_step_hyp_28846 : ℕ := W.c₄.den
  set h_eq_hyp_1488 : ℕ := W.c₆.den
  have hn : ((h_step_hyp_28846 * h_eq_hyp_1488 : ℕ) : ℚ) ≠ 0 := by positivity
  have e₄ : W.c₄ * (h_step_hyp_28846 : ℚ) = W.c₄.num := Rat.mul_den_eq_num W.c₄
  have e₆ : W.c₆ * (h_eq_hyp_1488 : ℚ) = W.c₆.num := Rat.mul_den_eq_num W.c₆
  set A₀ : ℤ := -27 * W.c₄.num * (h_step_hyp_28846 : ℤ) ^ 3 * (h_eq_hyp_1488 : ℤ) ^ 4
  set B₀ : ℤ := -54 * W.c₆.num * (h_step_hyp_28846 : ℤ) ^ 6 * (h_eq_hyp_1488 : ℤ) ^ 5
  have hA₀ : (A₀ : ℚ) = -27 * W.c₄ * ((h_step_hyp_28846 * h_eq_hyp_1488 : ℕ) : ℚ) ^ 4 := by
    simp only [A₀]; push_cast
    linear_combination (27 * (h_step_hyp_28846 : ℚ) ^ 3 * (h_eq_hyp_1488 : ℚ) ^ 4) * e₄
  have hB₀ : (B₀ : ℚ) = -54 * W.c₆ * ((h_step_hyp_28846 * h_eq_hyp_1488 : ℕ) : ℚ) ^ 6 := by
    simp only [B₀]; push_cast
    linear_combination (54 * (h_step_hyp_28846 : ℚ) ^ 6 * (h_eq_hyp_1488 : ℚ) ^ 5) * e₆
  have h_eq_hyp_3386 : (wittSubspaceDef_222 A₀ B₀ : ℚ) = -136048896 * ((h_step_hyp_28846 * h_eq_hyp_1488 : ℕ) : ℚ) ^ 12 * W.Δ := by
    simp only [wittSubspaceDef_222]; push_cast
    rw [hA₀, hB₀]
    push_cast
    linear_combination 78732 * ((h_step_hyp_28846 : ℚ) * h_eq_hyp_1488) ^ 12 * W.c_relation
  have h_le_hyp_4174 : wittSubspaceDef_222 A₀ B₀ ≠ 0 := by
    intro h
    have : (wittSubspaceDef_222 A₀ B₀ : ℚ) = 0 := by exact_mod_cast h
    rw [h_eq_hyp_3386] at this
    exact hΔ ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))
  obtain ⟨A, B, v, core_arithmetic_eq_lem_15176, hR, hAv, h_step_hyp_31994⟩ := core_arithmetic_eq_lem_6572 A₀ B₀ h_le_hyp_4174
  have hD : wittSubspaceDef_222 A B ≠ 0 := by
    intro h
    apply h_le_hyp_4174
    rw [hAv, h_step_hyp_31994]
    simp only [wittSubspaceDef_222] at h ⊢
    linear_combination v ^ 12 * h
  refine ⟨A, B, hD, hR, abelian_heights_eq_lem_1938 W (u := (v : ℚ) / (h_step_hyp_28846 * h_eq_hyp_1488 : ℕ))
    (div_ne_zero (by exact_mod_cast core_arithmetic_eq_lem_15176) hn) ?_ ?_⟩
  · have h_eq_hyp_8552 : (A₀ : ℚ) = (v : ℚ) ^ 4 * A := by exact_mod_cast hAv
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hn)]
    linear_combination h_eq_hyp_8552 - hA₀
  · have h_eq_hyp_8422 : (B₀ : ℚ) = (v : ℚ) ^ 6 * B := by exact_mod_cast h_step_hyp_31994
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hn)]
    linear_combination h_eq_hyp_8422 - hB₀

private lemma abs_le_lem_1550 {W W' : WeierstrassCurve ℚ}
    (e : W.toAffine.Point ≃+ W'.toAffine.Point) {a b : ℚ} (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : W'.toAffine.Nonsingular (a * x + b) y'), e (.some x y h) = .some (a * x + b) y' h') :
    ∃ C : ℝ, ∀ Q : W.toAffine.Point, |(e Q).naiveHeight - Q.naiveHeight| ≤ C := by
  obtain ⟨C, hC⟩ := log_height_eq_lem_72 a b ha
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

private lemma tendsto_prop_lem_18 (hL : IsTendstoNeZeroPred) {W : WeierstrassCurve ℚ}
    {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0) (e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B) {a b : ℚ}
    (ha : a ≠ 0)
    (he : ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
      (h' : (abelianHeightsDef_798 A B).toAffine.Nonsingular (a * x + b) y'),
      e (.some x y h) = .some (a * x + b) y' h') (P : W.toAffine.Point) :
    Tendsto (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (logHeightDef_4 (e P))) := by
  obtain ⟨C, hC⟩ := abs_le_lem_1550 e ha he
  have hdiff : Tendsto (fun m : ℕ ↦ ((2 ^ m) • e P).naiveHeight / 4 ^ m -
      ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 0) := by
    have h_eq_hyp_9550 : Tendsto (fun m : ℕ ↦ C / (4 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine squeeze_zero_norm (fun m ↦ ?_) h_eq_hyp_9550
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ m)]
    gcongr
    have h := hC ((2 ^ m) • P)
    rwa [map_nsmul] at h
  simpa using (hL A B hD (e P)).sub hdiff

private lemma abelian_heights_eq_of_log_abs_lem {W : WeierstrassCurve ℚ} (h : W.toAffine.Point → ℝ) (h0 : h 0 = 0)
    (hs : ∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) :
    h = fun Q ↦ Q.naiveHeight := by
  funext Q
  match Q with
  | 0 =>
    rw [h0, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_zero]
    simp
  | .some x y hxy =>
    rw [hs, Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some]
    simp [Rat.logHeight₁_eq_log_max, Nat.cast_max, Nat.cast_natAbs]

theorem abelian_heights_eq_lem_2454 : IsCoreArithmeticEqPred940 := by
  intro hL c t hc h_step_hyp_40504 h_step_hyp_54988 W hΔ
  obtain ⟨A, B, hD, hR, C, hC⟩ := abelian_heights_eq_lem_1972 W hΔ
  obtain ⟨e, a, b, ha, he⟩ : ∃ e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B, ∃ a b : ℚ, a ≠ 0 ∧
      ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
        (h' : (abelianHeightsDef_798 A B).toAffine.Nonsingular (a * x + b) y'),
        e (.some x y h) = .some (a * x + b) y' h' := by
    have key : ∀ W₂ : WeierstrassCurve ℚ, C • W = W₂ →
        ∃ e : W.toAffine.Point ≃+ W₂.toAffine.Point, ∃ a b : ℚ, a ≠ 0 ∧
          ∀ (x y : ℚ) (h : W.toAffine.Nonsingular x y), ∃ (y' : ℚ)
            (h' : W₂.toAffine.Nonsingular (a * x + b) y'),
            e (.some x y h) = .some (a * x + b) y' h' := by
      rintro _ rfl
      exact bij_eq_lem_12 W C
    exact key _ hC
  refine ⟨fun s hs ↦ ?_, fun h h0 hh P hP ↦ ?_⟩
  · have hcard := h_step_hyp_54988 A B hD (s.map e.toEquiv.toEmbedding) (by
      intro Q hQ
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hQ
      simpa using e.toAddMonoidHom.isOfFinAddOrder (hs P hP))
    simpa using hcard
  · obtain rfl := abelian_heights_eq_of_log_abs_lem h h0 hh
    rw [(tendsto_prop_lem_18 hL hD e ha he P).limUnder_eq]
    have hnt : ¬ IsOfFinAddOrder (e P) := by
      intro h
      apply hP
      simpa using e.symm.toAddMonoidHom.isOfFinAddOrder h
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_40504 A B hD hR (e P) hnt
    have matrix_eq_zero_lem_168 : Real.log 2 ≤ logAbsDef A B := Real.log_le_log (by norm_num) (le_max_right _ _)
    have hJ' : (1 / 2 : ℝ) ≤ logAbsDef A B := by linarith [Real.log_two_gt_d9]
    nlinarith

end Corollaries
