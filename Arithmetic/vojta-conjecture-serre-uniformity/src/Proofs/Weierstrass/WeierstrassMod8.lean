module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

theorem aux_lem_638 : auxDef_14231 := by
  intro hP hD W L z w hz hw aux_sym_8036
  have hx : aux_sym_2585 W L z ≠ aux_sym_2585 W L w := by simpa [aux_sym_2585] using aux_sym_8036
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 aux_sym_8036
  have h_step_44231 : W.toAffine.slope (aux_sym_2585 W L z) (aux_sym_2585 W L w) (weierstrassComplexDef_13 W L z)
      (weierstrassComplexDef_13 W L w) = (aux_sym_5740 L z w - W.a₁) / 2 := by
    have hdx : aux_sym_2585 W L z - aux_sym_2585 W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [aux_sym_2585]
      ring
    have hdy : weierstrassComplexDef_13 W L z - weierstrassComplexDef_13 W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [weierstrassComplexDef_13, aux_sym_2585]
      ring
    rw [Affine.slope_of_X_ne hx, aux_sym_5740, hdx, hdy]
    field_simp
  rw [h_step_44231]
  constructor
  · simp only [aux_sym_2585, Affine.addX, hP L z w hz hw aux_sym_8036, b₂]
    ring
  · simp only [aux_sym_2585, weierstrassComplexDef_13, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw aux_sym_8036, hP L z w hz hw aux_sym_8036, b₂]
    ring

end AuxNs3019
