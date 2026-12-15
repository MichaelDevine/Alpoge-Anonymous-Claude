module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private theorem convex_measure_eq_lem_1998 (W : WeierstrassCurve ℂ) (X : ℂ) :
    twoCubic W (X - W.b₂ / 12) = 4 * X ^ 3 - W.c₄ / 12 * X - W.c₆ / 216 := by
  simp only [twoCubic, c₄, c₆]
  ring

private theorem abelian_heights_iff_lem_10 (W : WeierstrassCurve ℂ) (x y : ℂ) :
    W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = twoCubic W x := by
  rw [Affine.equation_iff]
  simp only [twoCubic, b₂, b₄, b₆]
  constructor <;> intro h
  · linear_combination 4 * h
  · linear_combination h / 4

private theorem abelian_heights_eq_lem_2692 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) : abelianHeightsDef_48 L = W.Δ := by
  rw [abelianHeightsDef_48, hL.1, hL.2]
  linear_combination -W.c_relation / 1728

private theorem deriv_eq_lem_336 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : IsAbelianHeightsEqPred336 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z ^ 2 = twoCubic W (abelianHeightsDef_220 W L z) := by
  rw [L.derivWeierstrassP_sq z hz, abelianHeightsDef_220, convex_measure_eq_lem_1998, hL.1, hL.2]

private theorem deriv_eq_lem_492 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    2 * derivDef_62 W L z + W.a₁ * abelianHeightsDef_220 W L z + W.a₃ = L.derivWeierstrassP z := by
  rw [derivDef_62]
  ring

theorem abelian_heights_ne_zero_lem_292 : IsAbelianHeightsEqPred828 := by
  intro hF hH W L hL
  have hΔ : W.Δ ≠ 0 := abelian_heights_eq_lem_2692 hL ▸ (hH L).1
  refine ⟨fun z hz ↦ ?_, fun x y h ↦ ?_⟩
  · rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, abelian_heights_iff_lem_10,
      deriv_eq_lem_492, deriv_eq_lem_336 hL hz]
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  have hx : abelianHeightsDef_220 W L z = x := by
    rw [abelianHeightsDef_220, hzx]
    ring
  have hsq : L.derivWeierstrassP z ^ 2 = (2 * y + W.a₁ * x + W.a₃) ^ 2 := by
    rw [deriv_eq_lem_336 hL hz, hx, (abelian_heights_iff_lem_10 W x y).1 h]
  obtain hz' | hz' := sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  · refine ⟨z, hz, hx, ?_⟩
    rw [derivDef_62, hx, hz']
    ring
  · have hnx : abelianHeightsDef_220 W L (-z) = x := by rw [abelianHeightsDef_220, L.weierstrassP_neg, ← abelianHeightsDef_220, hx]
    refine ⟨-z, by rwa [neg_mem_iff], hnx, ?_⟩
    rw [derivDef_62, hnx, L.derivWeierstrassP_neg, hz']
    ring

end Corollaries
