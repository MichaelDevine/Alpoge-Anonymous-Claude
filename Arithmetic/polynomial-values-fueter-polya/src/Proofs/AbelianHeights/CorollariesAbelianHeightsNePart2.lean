module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIffPart2
public import Proofs.AbelianHeights.CorollariesSumZmodEq

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

theorem abelian_heights_ne_of_prime_zmod_lem (hF : IsAbelianHeightsExistsPred152) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : IsAbelianHeightsEqPred336 W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : IsZmodPropPred20 W p e) {ω : ℂ}
    {t n : ℤ} (h_step_hyp_19594 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_mem_hyp_572 : ∀ γ ∈ convexMeasureDef_76 L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (matrixMatrixDef_236 W L z) = matrixMatrixDef_236 W L (ω * z)) (c : ZMod p) :
    matrixZmodZmodDef_6 e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set h_step_hyp_19362 : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with h_step_hyp_50872
  have h_le_hyp_12496 : ∀ z, h_step_hyp_19362 (matrixMatrixDef_236 W L z) = matrixMatrixDef_236 W L ((ω - m) * z) := by
    intro z
    have hmul : m • matrixMatrixDef_236 W L z = matrixMatrixDef_236 W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (abelianHeightsDef_606 hF hL) m z).symm
    have hsub : matrixMatrixDef_236 W L (ω * z - m * z) =
        matrixMatrixDef_236 W L (ω * z) - matrixMatrixDef_236 W L (m * z) :=
      map_sub (abelianHeightsDef_606 hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have h_step_hyp_14332 : ∀ a, h_step_hyp_19362 (e a) = 0 := by
    intro a
    have h1 := abelian_heights_eq_of_zmod_lem_10 (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [h_step_hyp_50872, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := h_mem_hyp_572 _ ((abelian_heights_iff_lem_84 hF hL hL he h_le_hyp_12496).1 h_step_hyp_14332)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_zmod_eq_hyp_14 : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have core_arithmetic_eq_of_has_deriv_lem : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im h_zmod_eq_hyp_14
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 core_arithmetic_eq_of_has_deriv_lem with h0 | h0
  ·
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h_step_hyp_19594
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at core_arithmetic_eq_of_has_deriv_lem_2
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end Corollaries
