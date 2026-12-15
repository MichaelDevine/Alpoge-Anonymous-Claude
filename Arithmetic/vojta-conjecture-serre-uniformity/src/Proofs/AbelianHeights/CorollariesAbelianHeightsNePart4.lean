module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open WeierstrassCurve

theorem abelian_heights_ne_lem : IsAbelianHeightsEqPred1198 := by
  intro hP hD W L z w hz hw coeff_ne_zero_of_val_lem
  have hx : abelianHeightsDef_220 W L z ≠ abelianHeightsDef_220 W L w := by simpa [abelianHeightsDef_220] using coeff_ne_zero_of_val_lem
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
  have h_step_hyp_49996 : W.toAffine.slope (abelianHeightsDef_220 W L z) (abelianHeightsDef_220 W L w) (derivDef_62 W L z)
      (derivDef_62 W L w) = (derivDef_72 L z w - W.a₁) / 2 := by
    have hdx : abelianHeightsDef_220 W L z - abelianHeightsDef_220 W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [abelianHeightsDef_220]
      ring
    have hdy : derivDef_62 W L z - derivDef_62 W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [derivDef_62, abelianHeightsDef_220]
      ring
    rw [Affine.slope_of_X_ne hx, derivDef_72, hdx, hdy]
    field_simp
  rw [h_step_hyp_49996]
  constructor
  · simp only [abelianHeightsDef_220, Affine.addX, hP L z w hz hw coeff_ne_zero_of_val_lem, b₂]
    ring
  · simp only [abelianHeightsDef_220, derivDef_62, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw coeff_ne_zero_of_val_lem, hP L z w hz hw coeff_ne_zero_of_val_lem, b₂]
    ring

end Corollaries
