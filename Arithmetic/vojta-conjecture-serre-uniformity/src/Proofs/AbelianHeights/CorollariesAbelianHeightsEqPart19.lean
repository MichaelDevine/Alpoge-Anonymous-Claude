module
public import Proofs.MatrixLinear.CorollariesMatrixLinearIffPart4
public import Proofs.AbelianHeights.CorollariesAbelianHeightsIff
public import Proofs.AbelianHeights.CorollariesAbelianHeights346
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart7

@[expose] public section

namespace Corollaries

private lemma abelian_heights_eq_lem_2346 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem abelian_heights_prop_lem_592 (h_step_hyp_12104 : IsMatrixDetEqPred2) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 (W.map σ) L) (h : ¬ IsAbelianHeightsExistsPred54 W σ) : IsIntegral ℤ (jInv W) := by
  obtain ⟨γ, hγ, h_step_hyp_49466⟩ := abelian_heights_ne_lem_22 hL h
  obtain ⟨τ₀, c, A, hc, h_step_hyp_7594, hA, hfix⟩ := matrix_det_iff_lem hγ h_step_hyp_49466
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := deriv_iff_lem_18 (abelianHeightsDef_192 τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', h_step_hyp_7594]
  have h₂ : L.g₂ = c ^ 4 * (abelianHeightsDef_192 τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_2346 heq]
  have h₃ : L.g₃ = c ^ 6 * (abelianHeightsDef_192 τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_2346 heq]
  obtain ⟨hc₄, h_ne_zero_hyp_1800⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at h_ne_zero_hyp_1800
  have e₄ : σ W.c₄ = c ^ 4 * abelianHeightsDef_246 τ₀ := by
    rw [abelianHeightsDef_246]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * abelianHeightsDef_328 τ₀ := by
    rw [abelianHeightsDef_328]
    linear_combination (-216) * h_ne_zero_hyp_1800 + 216 * h₃
  have h_eq_hyp_5196 : σ W.Δ = c ^ 12 * abelianHeightsDef_74 τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [abelianHeightsDef_74]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (jInv W) = discrMatrixDef τ₀ := by
    rw [← matrix_eq_zero_lem_168 τ₀, RingHom.toIntAlgHom_apply, jInv, map_div₀, map_pow, e₄, h_eq_hyp_5196, zmodDef_170, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ h_step_hyp_12104 A hA τ₀ hfix)

end Corollaries
