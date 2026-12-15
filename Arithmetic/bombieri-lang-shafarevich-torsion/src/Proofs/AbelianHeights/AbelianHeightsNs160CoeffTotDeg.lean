import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CInjExistsPred34

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AbelianHeightsNs446.C.AbelianHeightsNs160

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

theorem coeff_tot_deg_le_of_abs_lem (l : towerBound) {x y : towerBound} (h : (CoreArithmeticNs2748 l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [CoreArithmeticNs2748] at e
  linear_combination e

theorem abelian_heights_eq_lem_2186 (l x y : towerBound) : (CoreArithmeticNs2748 l).toAffine.negY x y = -y := by
  simp [negY, CoreArithmeticNs2748]

theorem abelian_heights_eq_lem_416 (l x : towerBound) : (f l).eval x = x ^ 3 + polynomial_rings_le_lem_2 l * x ^ 2 + l * x := by
  simp [f, polynomial_rings_le_lem_2]
  ring

theorem abs_eq_zero_lem_6 (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) : wittSubspaceDef_1026 (-T) = wittSubspaceDef_1026 T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem abelian_heights_eq_zero_lem_14 (l : towerBound) : wittSubspaceDef_1026 (0 : (CoreArithmeticNs2748 l).toAffine.Point) = 0 := rfl

theorem mvpoly_poly_eq_lem_28 (l IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 sqrtDef_2 sqrtDef_16 : towerBound) (hS : (CoreArithmeticNs2748 l).toAffine.Nonsingular IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506)
    (hT : (CoreArithmeticNs2748 l).toAffine.Nonsingular sqrtDef_2 sqrtDef_16) (hx : IsCoreArithmeticLtPred36 ≠ sqrtDef_2) :
    wittSubspaceDef_1026 (Point.some IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 hS + Point.some sqrtDef_2 sqrtDef_16 hT) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 =
      (polynomial_rings_eq_lem_4506 - sqrtDef_16) ^ 2 - (polynomial_rings_le_lem_2 l + IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : IsCoreArithmeticLtPred36 - sqrtDef_2 ≠ 0 := sub_ne_zero.mpr hx
  simp only [wittSubspaceDef_1026, addX, slope_of_X_ne hx]
  simp only [CoreArithmeticNs2748]
  field_simp
  ring

theorem convexMeasureDef_116 (c u v : towerBound) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end AbelianHeightsNs446.C.AbelianHeightsNs160

namespace AbelianHeightsNs446.C.AbelianHeightsNs160

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {towerBound : Type} [Field towerBound] [DecidableEq towerBound]

theorem abelian_heights_eq_lem_1338 (l IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 sqrtDef_2 sqrtDef_16 : towerBound) (hS : (CoreArithmeticNs2748 l).toAffine.Nonsingular IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506)
    (hT : (CoreArithmeticNs2748 l).toAffine.Nonsingular sqrtDef_2 sqrtDef_16) (hx : IsCoreArithmeticLtPred36 ≠ sqrtDef_2) :
    wittSubspaceDef_1026 (Point.some IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 hS - Point.some sqrtDef_2 sqrtDef_16 hT) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 =
      (polynomial_rings_eq_lem_4506 + sqrtDef_16) ^ 2 - (polynomial_rings_le_lem_2 l + IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, mvpoly_poly_eq_lem_28 l IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 sqrtDef_2 _ hS _ hx, abelian_heights_eq_lem_2186]
  ring

theorem abelian_heights_ne_lem_4 (l : towerBound) (S T : (CoreArithmeticNs2748 l).toAffine.Point) (hS0 : S ≠ 0) (val_fld_2864 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : wittSubspaceDef_1026 S ≠ wittSubspaceDef_1026 T := by
  rcases S with _ | ⟨IsCoreArithmeticLtPred36, polynomial_rings_eq_lem_4506, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtDef_2, sqrtDef_16, hT⟩
  · exact absurd rfl val_fld_2864
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem polynomialRingsDef_58 (l : towerBound) (S T : (CoreArithmeticNs2748 l).toAffine.Point) (hS0 : S ≠ 0) (val_fld_2864 : T ≠ 0)
    (hx : wittSubspaceDef_1026 S ≠ wittSubspaceDef_1026 T) :
    wittSubspaceDef_1026 (S + T) * wittSubspaceDef_1026 (S - T) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 = (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 ∧
      (wittSubspaceDef_1026 (S + T) + wittSubspaceDef_1026 (S - T)) * (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 =
        2 * (wittSubspaceDef_1026 S + wittSubspaceDef_1026 T) * (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T + l) + 4 * polynomial_rings_le_lem_2 l * wittSubspaceDef_1026 S * wittSubspaceDef_1026 T := by
  rcases S with _ | ⟨IsCoreArithmeticLtPred36, polynomial_rings_eq_lem_4506, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨sqrtDef_2, sqrtDef_16, hT⟩
  · exact absurd rfl val_fld_2864
  have hx' : IsCoreArithmeticLtPred36 ≠ sqrtDef_2 := hx
  have hP := mvpoly_poly_eq_lem_28 l IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 sqrtDef_2 sqrtDef_16 hS hT hx'
  have hM := abelian_heights_eq_lem_1338 l IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 sqrtDef_2 sqrtDef_16 hS hT hx'
  have coreArithmeticDef_1410 := coeff_tot_deg_le_of_abs_lem l hS
  have eT := coeff_tot_deg_le_of_abs_lem l hT
  have det_eq_lem_132 : (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 = (IsCoreArithmeticLtPred36 * sqrtDef_2 - l) ^ 2 ∧ (_ + _) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2 =
    2 * (IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 * sqrtDef_2 + l) + 4 * polynomial_rings_le_lem_2 l * IsCoreArithmeticLtPred36 * sqrtDef_2
  constructor
  · apply mul_right_cancel₀ det_eq_lem_132
    linear_combination (wittSubspaceDef_1026 (Point.some IsCoreArithmeticLtPred36 polynomial_rings_eq_lem_4506 hS - Point.some sqrtDef_2 sqrtDef_16 hT) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2) * hP +
      ((polynomial_rings_eq_lem_4506 - sqrtDef_16) ^ 2 - (polynomial_rings_le_lem_2 l + IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2) * hM +
      ((polynomial_rings_eq_lem_4506 ^ 2 - sqrtDef_16 ^ 2 + (IsCoreArithmeticLtPred36 ^ 3 + polynomial_rings_le_lem_2 l * IsCoreArithmeticLtPred36 ^ 2 + l * IsCoreArithmeticLtPred36) - (sqrtDef_2 ^ 3 + polynomial_rings_le_lem_2 l * sqrtDef_2 ^ 2 + l * sqrtDef_2)) -
        2 * (polynomial_rings_le_lem_2 l + IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2) * coreArithmeticDef_1410 +
      (-(polynomial_rings_eq_lem_4506 ^ 2 - sqrtDef_16 ^ 2 + (IsCoreArithmeticLtPred36 ^ 3 + polynomial_rings_le_lem_2 l * IsCoreArithmeticLtPred36 ^ 2 + l * IsCoreArithmeticLtPred36) - (sqrtDef_2 ^ 3 + polynomial_rings_le_lem_2 l * sqrtDef_2 ^ 2 + l * sqrtDef_2)) -
        2 * (polynomial_rings_le_lem_2 l + IsCoreArithmeticLtPred36 + sqrtDef_2) * (IsCoreArithmeticLtPred36 - sqrtDef_2) ^ 2) * eT
  · linear_combination hP + hM + 2 * coreArithmeticDef_1410 + 2 * eT

theorem abelian_heights_ne_zero_lem_68 (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) (val_fld_2864 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (wittSubspaceDef_1026 T) ≠ 0 ∧ 4 * (f l).eval (wittSubspaceDef_1026 T) ≠ 0 ∧
      wittSubspaceDef_1026 (T + T) = (wittSubspaceDef_1026 T ^ 2 - l) ^ 2 / (4 * (f l).eval (wittSubspaceDef_1026 T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl val_fld_2864
  have hy : y ≠ (CoreArithmeticNs2748 l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := abelian_heights_eq_lem_2186 l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := coeff_tot_deg_le_of_abs_lem l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [abelian_heights_eq_lem_416]; linear_combination (-4) * e
  have h_step_hyp_39748 : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => h_step_hyp_39748 (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), h_step_hyp_39748, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (CoreArithmeticNs2748 l).toAffine.slope x x y y with h_log_abs_hyp_20
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * polynomial_rings_le_lem_2 l * x + l := by
    rw [h_log_abs_hyp_20, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [CoreArithmeticNs2748]
  rw [eq_div_iff h_step_hyp_39748, abelian_heights_eq_lem_416]
  simp only [addX, CoreArithmeticNs2748]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * polynomial_rings_le_lem_2 l * x + l)) * hL - 4 * L ^ 2 * e

theorem abelian_heights_eq_lem_686 (l : towerBound) (hl : l ≠ 0) (T : (CoreArithmeticNs2748 l).toAffine.Point) (val_fld_2864 : T ≠ 0)
    (h_step_hyp_45116 : T ≠ absDef_32 l hl) : wittSubspaceDef_1026 (T + absDef_32 l hl) = l / wittSubspaceDef_1026 T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl val_fld_2864
  have e := coeff_tot_deg_le_of_abs_lem l h
  have hx : x ≠ 0 := by
    intro hx0
    apply h_step_hyp_45116
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [absDef_32, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show wittSubspaceDef_1026 (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (CoreArithmeticNs2748 l).toAffine.slope x 0 y 0 with h_log_abs_hyp_20
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [h_log_abs_hyp_20, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, CoreArithmeticNs2748]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem abelian_heights_eq_lem_728 (l x : towerBound) :
    2 * (x + x) * (x * x + l) + 4 * polynomial_rings_le_lem_2 l * x * x = 4 * (f l).eval x := by
  rw [abelian_heights_eq_lem_416]; ring

theorem poly_eq_lem_218 (c b s2 u v : towerBound) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [convexMeasureDef_116, h1, h2]

theorem abelian_heights_ne_zero_lem_132 [CharZero towerBound] (l : towerBound) (T : (CoreArithmeticNs2748 l).toAffine.Point) (val_fld_2864 : T ≠ 0)
    (hc : wittSubspaceDef_1026 T * wittSubspaceDef_1026 T ≠ l) :
    (T + T ≠ 0 → wittSubspaceDef_1026 (T + T) ≠ 0) ∧
      (wittSubspaceDef_1026 T * wittSubspaceDef_1026 T - l) ^ 2 * (wittSubspaceDef_1026 (T + T))⁻¹ = 4 * (f l).eval (wittSubspaceDef_1026 T) := by
  have norm_le_lem_26 : (wittSubspaceDef_1026 T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, abelian_heights_eq_zero_lem_14, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl val_fld_2864
    have hy : y = (CoreArithmeticNs2748 l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [abelian_heights_eq_lem_2186] at hy
    have hy0 : y = 0 := by
      have : (2 : towerBound) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := coeff_tot_deg_le_of_abs_lem l h
    show 0 = 4 * (f l).eval x
    rw [abelian_heights_eq_lem_416]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, h_step_hyp_39748, hx2⟩ := abelian_heights_ne_zero_lem_68 l T val_fld_2864 h2
    have coeff_ne_zero_of_val_lem : wittSubspaceDef_1026 (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero norm_le_lem_26 h_step_hyp_39748
    refine ⟨fun _ => coeff_ne_zero_of_val_lem, ?_⟩
    rw [hx2, inv_div, show (wittSubspaceDef_1026 T * wittSubspaceDef_1026 T - l) ^ 2 = (wittSubspaceDef_1026 T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ norm_le_lem_26]

end

end AbelianHeightsNs446.C.AbelianHeightsNs160

namespace AbelianHeightsNs446.C

open Polynomial WeierstrassCurve.Affine

theorem abelian_heights_eq_lem_3104 : IsAbelianHeightsNeZeroPred10 := by
  intro towerBound _ _ _ l _ _ S T hS0 val_fld_2864 h1 h2
  exact AbelianHeightsNs160.polynomialRingsDef_58 l S T hS0 val_fld_2864 (AbelianHeightsNs160.abelian_heights_ne_lem_4 l S T hS0 val_fld_2864 h1 h2)

theorem core_arithmetic_eq_lem_9166 : IsDerivEqPred18 := by
  intro towerBound _ l IsCoreArithmeticLtPred36 sqrtDef_2
  simp [f, polynomial_rings_le_lem_2]
  ring

theorem abelian_heights_eq_lem_1052 : IsAbelianHeightsNeZeroPred40 := by
  intro towerBound _ _ _ l _ _ T val_fld_2864 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := AbelianHeightsNs160.abelian_heights_ne_zero_lem_68 l T val_fld_2864 h2
  exact ⟨hf, hx⟩

theorem abelian_heights_eq_lem_2082 : IsAbelianHeightsNeZeroPred76 := by
  intro towerBound _ _ _ l hl _ T val_fld_2864 h_step_hyp_45116
  exact AbelianHeightsNs160.abelian_heights_eq_lem_686 l hl T val_fld_2864 h_step_hyp_45116

theorem abs_eq_lem_714 : IsPolyNeZeroPred := by
  intro towerBound _ _ _ l _ _ S T hS0 val_fld_2864 hc
  by_cases hx : wittSubspaceDef_1026 S = wittSubspaceDef_1026 T
  · rcases S with _ | ⟨IsCoreArithmeticLtPred36, polynomial_rings_eq_lem_4506, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨sqrtDef_2, sqrtDef_16, hT⟩
    · exact absurd rfl val_fld_2864
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨coeff_ne_zero_of_val_lem, hmul⟩ := AbelianHeightsNs160.abelian_heights_ne_zero_lem_132 l _ val_fld_2864 hc
      rw [sub_self, AbelianHeightsNs160.abelian_heights_eq_zero_lem_14, inv_zero]
      refine ⟨coeff_ne_zero_of_val_lem, fun h' => absurd rfl h', AbelianHeightsNs160.poly_eq_lem_218 _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, AbelianHeightsNs160.abelian_heights_eq_lem_728]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [AbelianHeightsNs160.abs_eq_zero_lem_6] at hc
      obtain ⟨coeff_ne_zero_of_val_lem, hmul⟩ := AbelianHeightsNs160.abelian_heights_ne_zero_lem_132 l _ val_fld_2864 hc
      rw [neg_add_cancel, show -Point.some sqrtDef_2 sqrtDef_16 hT - Point.some sqrtDef_2 sqrtDef_16 hT =
        -(Point.some sqrtDef_2 sqrtDef_16 hT + Point.some sqrtDef_2 sqrtDef_16 hT) by abel]
      simp only [AbelianHeightsNs160.abs_eq_zero_lem_6, AbelianHeightsNs160.abelian_heights_eq_zero_lem_14, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => coeff_ne_zero_of_val_lem (fun h2 => h' (by rw [h2, neg_zero])),
        AbelianHeightsNs160.poly_eq_lem_218 _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, AbelianHeightsNs160.abelian_heights_eq_lem_728]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := AbelianHeightsNs160.polynomialRingsDef_58 l S T hS0 val_fld_2864 hx
    have hc0 : (wittSubspaceDef_1026 S * wittSubspaceDef_1026 T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (wittSubspaceDef_1026 S - wittSubspaceDef_1026 T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : wittSubspaceDef_1026 (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : wittSubspaceDef_1026 (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, AbelianHeightsNs160.poly_eq_lem_218 _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end AbelianHeightsNs446.C
