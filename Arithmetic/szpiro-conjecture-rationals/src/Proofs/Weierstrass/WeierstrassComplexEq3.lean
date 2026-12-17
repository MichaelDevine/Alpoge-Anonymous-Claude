module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

private theorem eq_of_weierstrass_complex_lem_4 (W : WeierstrassCurve ℂ) (X : ℂ) :
    aux_sym_6085 W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [aux_sym_6085, c₄, c₆]
  ring

private theorem iff_of_weierstrass_complex_lem (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = aux_sym_6085 W x := by
  rw [Affine.equation_iff]
  simp only [aux_sym_6085, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem eq_of_weierstrass_complex_lem_14 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) : complexDef_31 L = W.Δ := by
  rw [complexDef_31, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem eq_of_weierstrass_complex_lem_5 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : weierstrassComplexDef_10 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = aux_sym_6085 W (aux_sym_2585 W L z) := by
  rw [L.derivWeierstrassP_sq z hz, aux_sym_2585, eq_of_weierstrass_complex_lem_4, hL.1, hL.2]

private theorem eq_of_weierstrass_complex_lem_10 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * weierstrassComplexDef_13 W L z + W.a₁ * aux_sym_2585 W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [weierstrassComplexDef_13]
  ring

theorem aux_lem_25227 : auxDef_10025 := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := eq_of_weierstrass_complex_lem_14 hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, iff_of_weierstrass_complex_lem,
      eq_of_weierstrass_complex_lem_10, eq_of_weierstrass_complex_lem_5 hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : aux_sym_2585 W L z = x := by
    rw [aux_sym_2585, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [eq_of_weierstrass_complex_lem_5 hL hz, hx, (iff_of_weierstrass_complex_lem W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [weierstrassComplexDef_13, hx, hz']
    ring
  · have hnx : aux_sym_2585 W L (-z) = x := by rw [aux_sym_2585, L.weierstrassP_neg, ← aux_sym_2585, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [weierstrassComplexDef_13, hnx, L.derivWeierstrassP_neg, hz']
    ring

end AuxNs3019
