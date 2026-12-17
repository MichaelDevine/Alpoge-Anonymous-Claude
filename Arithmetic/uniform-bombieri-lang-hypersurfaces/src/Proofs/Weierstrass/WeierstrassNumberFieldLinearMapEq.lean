module
public import Proofs.Matrix.MatrixDetLinIndepIff
public import Proofs.Weierstrass.WeierstrassLinIndepRingHomIff
public import Proofs.Weierstrass.WeierstrassLinIndepComplex
public import Proofs.NumberField.NumberFieldPolyMatrix21

@[expose] public section

namespace AuxNs3019

private lemma aux_eq_lem_12086 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem of_weierstrass_number_field_lem_11 (h_step_10666 : matrixDetComplexDef_44) (aux_sym_5952 : auxDef_3268) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : weierstrassComplexDef_10 (W.map σ) L) (h : ¬ weierstrassRingHomComplexDef_4 W σ) : IsIntegral ℤ (aux_sym_4971 W) := by
  obtain ⟨γ, hγ, h_step_43789⟩ := ne_of_weierstrass_ring_hom_lem hL h
  obtain ⟨τ₀, c, A, hc, h_step_6662, hA, hfix⟩ := matrix_det_iff_lem_4 hγ h_step_43789
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := weierstrass_iff_of_complex_lem_2 (aux_sym_2315 τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', h_step_6662]
  have h₂ : L.g₂ = c ^ 4 * (aux_sym_2315 τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, aux_eq_lem_12086 heq]
  have h₃ : L.g₃ = c ^ 6 * (aux_sym_2315 τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, aux_eq_lem_12086 heq]
  obtain ⟨hc₄, h_step_48336⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at h_step_48336
  have e₄ : σ W.c₄ = c ^ 4 * complexDef_157 τ₀ := by
    rw [complexDef_157]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * complexDef_214 τ₀ := by
    rw [complexDef_214]
    linear_combination (-216) * h_step_48336 + 216 * h₃
  have h_step_30130 : σ W.Δ = c ^ 12 * complexDef_55 τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [complexDef_55]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (aux_sym_4971 W) = aux_sym_10519 τ₀ := by
    rw [← aux_sym_5952 τ₀, RingHom.toIntAlgHom_apply, aux_sym_4971, map_div₀, map_pow, e₄, h_step_30130, aux_sym_4549, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ h_step_10666 A hA τ₀ hfix)

end AuxNs3019
