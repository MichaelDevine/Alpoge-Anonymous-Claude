module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomIff
public import Proofs.Weierstrass.WeierstrassMatrixZmodEqZero

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine

theorem ne_of_weierstrass_zmod_lem (hF : weierstrassComplexDef_18) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : weierstrassComplexDef_10 W L) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} (he : weierstrassZmodComplexDef_5 W p e) {ω : ℂ}
    {t n : ℤ} (h_step_17356 : ω ^ 2 = t * ω - n) (ht : t ^ 2 < 4 * n)
    (h_step_6962 : ∀ γ ∈ aux_decl_480 L L, ∃ a b : ℤ, γ = a + b * ω)
    {Ψ : W.toAffine.Point →+ W.toAffine.Point}
    (hΨ : ∀ z, Ψ (aux_sym_8733 W L z) = aux_sym_8733 W L (ω * z)) (c : ZMod p) :
    weierstrassMatrixZmodDef e e Ψ ≠ c • 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ZMod p) = c := ⟨(c.val : ℤ), by simp⟩
  intro h
  set h_step_17131 : W.toAffine.Point →+ W.toAffine.Point := Ψ - m • AddMonoidHom.id _ with h_step_45044
  have h_step_44832 : ∀ z, h_step_17131 (aux_sym_8733 W L z) = aux_sym_8733 W L ((ω - m) * z) := by
    intro z
    have hmul : m • aux_sym_8733 W L z = aux_sym_8733 W L (m * z) := by
      rw [← zsmul_eq_mul]
      exact (map_zsmul (complexDef_458 hF hL) m z).symm
    have hsub : aux_sym_8733 W L (ω * z - m * z) =
        aux_sym_8733 W L (ω * z) - aux_sym_8733 W L (m * z) :=
      map_sub (complexDef_458 hF hL) _ _
    rw [sub_mul, hsub, ← hmul, ← hΨ]
    rfl
  have h_step_12634 : ∀ a, h_step_17131 (e a) = 0 := by
    intro a
    have h1 := matrix_eq_of_zmod_lem_4 (e₁ := e) he Ψ a
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, ← hm, Int.cast_smul_eq_zsmul] at h1
    rw [h_step_45044, AddMonoidHom.sub_apply, ← h1, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      map_zsmul, sub_self]
  obtain ⟨a, b, hab⟩ := h_step_6962 _ ((iff_of_complex_lem_52 hF hL hL he h_step_44832).1 h_step_12634)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_step_12015 : ω - m = p * (a + b * ω) := by
    rw [← hab, mul_div_cancel₀ _ hp0]
  have aux_sym_6739 : ω.im * (1 - p * b) = 0 := by
    have := congrArg Complex.im h_step_12015
    simp only [Complex.sub_im, Complex.intCast_im, sub_zero, Complex.mul_im, Complex.natCast_re,
      Complex.add_im, Complex.intCast_re, zero_mul, add_zero, zero_add, Complex.natCast_im,
      Complex.add_re, Complex.mul_re] at this
    linear_combination this
  rcases mul_eq_zero.1 aux_sym_6739 with h0 | h0
  ·
    have aux_sym_8919 := congrArg Complex.re h_step_17356
    simp only [pow_two, Complex.mul_re, h0, mul_zero, sub_zero, Complex.sub_re,
      Complex.intCast_re, Complex.intCast_im] at aux_sym_8919
    have ht' : (t : ℝ) ^ 2 < 4 * n := by exact_mod_cast ht
    nlinarith [sq_nonneg (2 * ω.re - t)]
  ·
    have h1 : (p : ℤ) * b = 1 := by
      have : (p : ℝ) * b = 1 := by linarith
      exact_mod_cast this
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h1
    exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast this)

end AuxNs3019
