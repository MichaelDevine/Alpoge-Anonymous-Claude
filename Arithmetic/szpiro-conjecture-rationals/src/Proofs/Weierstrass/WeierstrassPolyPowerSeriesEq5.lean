module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019

open PowerSeries WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma eq_of_power_series_alg_hom_lem (ι : k⟦X⟧ →ₐ[k] K) (a : k) : ι (C a) = algebraMap k K a := by
  rw [← ι.commutes a, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private lemma eq_of_weierstrass_power_series_lem_6 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) :
    P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = P.1 ^ 3 := by
  linear_combination hP.2.2

private lemma eq_of_weierstrass_power_series_lem_5 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) :
    constantCoeff (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = 1 := by
  simp [hP.1, hP.2.1]

private lemma iff_of_weierstrass_power_series_lem (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) : P.1 = 0 ↔ P.2 = 0 := by
  have aux_sym_6589 := eq_of_weierstrass_power_series_lem_5 W hP
  have aux_sym_10642 : (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) ≠ 0 := fun h => by simp [h] at aux_sym_6589
  have h := eq_of_weierstrass_power_series_lem_6 W hP
  constructor
  · intro ht
    have h0 : P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
        C W.a₆ * P.2 ^ 2) = 0 := by rw [h, ht, zero_pow (by norm_num)]
    exact (mul_eq_zero.mp h0).resolve_right aux_sym_10642
  · intro hw
    rw [hw, zero_mul] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm

private lemma eq_of_weierstrass_power_series_lem_2 (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) : constantCoeff (weierstrassPowerSeriesDef_11 W P) = 1 := by
  simp [weierstrassPowerSeriesDef_11, hP.1, hP.2.1]

private lemma of_weierstrass_power_series_lem (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    {P : k⟦X⟧ × k⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) (hU : ι (weierstrassPowerSeriesDef_11 W P) ≠ 0)
    (hw : ι P.2 ≠ 0) {x y : K} (hx : x * ι P.2 = ι P.1) (hy : y * ι P.2 = -1) :
    (W.baseChange K).toAffine.Nonsingular x y := by
  have hrel := congrArg ι hP.2.2
  simp only [weierstrassPowerSeriesDef_11, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, eq_of_power_series_alg_hom_lem]
    at hrel hU
  rw [← hx] at hrel hU
  set w := ι P.2
  have hE : y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
      (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x + algebraMap k K W.a₆) =
      0 := by
    have h3 : w ^ 3 * (y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
        (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x +
          algebraMap k K W.a₆)) = 0 := by
      linear_combination (w * (y * w - 1) + algebraMap k K W.a₁ * x * w ^ 2 +
        algebraMap k K W.a₃ * w ^ 2) * hy + hrel
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hw)
  simp only [Affine.nonsingular_iff', Affine.equation_iff', WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  refine ⟨hE, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hX, hY⟩ := hc
  apply hU
  linear_combination w * hY - x * w ^ 2 * hX + 3 * w ^ 2 * hE -
    (3 * y * w - 1 + 2 * algebraMap k K W.a₁ * x * w + 3 * algebraMap k K W.a₃ * w) * hy

private lemma aeval_lem_18 {s : k⟦X⟧} (hs : constantCoeff s = 0) (p : Polynomial k) :
    constantCoeff (Polynomial.aeval s p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n => simp [hs, Polynomial.coeff_monomial]

private lemma of_power_series_lem_12 {s : k⟦X⟧} (hs : constantCoeff s = 0)
    (hs0 : s ≠ 0) : Transcendental k s := by
  intro halg
  have hint := halg.isIntegral
  apply minpoly.coeff_zero_ne_zero hint hs0
  rw [← aeval_lem_18 hs, minpoly.aeval, map_zero]

private lemma of_weierstrass_power_series_lem_5 (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    (hι : Function.Injective ι) {P : k⟦X⟧ × k⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P)
    (ht : P.1 ≠ 0) {x : K} (hx : x * ι P.2 = ι P.1) : Transcendental k x := by
  set v := 1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
    C W.a₆ * P.2 ^ 2
  have aux_sym_6589 : constantCoeff v ≠ 0 := by simp [v, eq_of_weierstrass_power_series_lem_5 W hP]
  have h_step_51869 := PowerSeries.mul_inv_cancel v aux_sym_6589
  have h_step_41242 : v⁻¹ ≠ 0 := fun h => by simp [h] at h_step_51869
  set s := P.1 ^ 2 * v⁻¹ with h_step_18713
  have hws : P.2 = P.1 * s := by
    calc P.2 = P.2 * v * v⁻¹ := by rw [mul_assoc, h_step_51869, mul_one]
      _ = P.1 * s := by rw [eq_of_weierstrass_power_series_lem_6 W hP, h_step_18713]; ring
  have h_step_3491 : ι P.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr ht
  have hxs : x * ι s = 1 := by
    apply mul_left_cancel₀ h_step_3491
    rw [hws, map_mul] at hx
    linear_combination hx
  have h_step_48036 : ι s = x⁻¹ := eq_inv_of_mul_eq_one_right hxs
  have hs : constantCoeff s = 0 := by simp [h_step_18713, hP.1]
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) h_step_41242
  intro halg
  apply of_power_series_lem_12 hs hs0
  rw [← isAlgebraic_algHom_iff ι hι, h_step_48036]
  exact IsAlgebraic.inv_iff.mpr halg

theorem aux_lem_11584 : weierstrassPowerSeriesAlgHomDef_2 := by
  intro k K _ _ _ W ι hι P hP
  by_cases ht : P.1 = 0
  · have hw : P.2 = 0 := (iff_of_weierstrass_power_series_lem W hP).mp ht
    refine ⟨⟨0, Or.inl ⟨ht, rfl⟩, ?_⟩, ?_⟩
    · rintro Q (⟨-, hQ⟩ | ⟨x, y, h, -, -, hy⟩)
      · exact hQ
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
    · rintro x y h (⟨-, hQ⟩ | ⟨x', y', h', -, -, hy⟩)
      · exact absurd hQ (Affine.Point.some_ne_zero h)
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
  · have hw : ι P.2 ≠ 0 :=
      (map_ne_zero_iff ι hι).mpr fun h => ht ((iff_of_weierstrass_power_series_lem W hP).mpr h)
    have hU : ι (weierstrassPowerSeriesDef_11 W P) ≠ 0 := by
      rw [map_ne_zero_iff ι hι]
      intro h
      have := eq_of_weierstrass_power_series_lem_2 W hP
      simp [h] at this
    have hx : ι P.1 / ι P.2 * ι P.2 = ι P.1 := div_mul_cancel₀ _ hw
    have hy : -1 / ι P.2 * ι P.2 = -1 := div_mul_cancel₀ _ hw
    refine ⟨⟨.some _ _ (of_weierstrass_power_series_lem W ι hP hU hw hx hy),
      Or.inr ⟨_, _, _, rfl, hx, hy⟩, ?_⟩, ?_⟩
    · rintro Q (⟨h0, -⟩ | ⟨x, y, h, rfl, hx', hy'⟩)
      · exact absurd h0 ht
      · have ex : x = ι P.1 / ι P.2 := eq_div_of_mul_eq hw hx'
        have aux_sym_5223 : y = -1 / ι P.2 := eq_div_of_mul_eq hw hy'
        subst ex aux_sym_5223
        rfl
    · rintro x y h (⟨h0, -⟩ | ⟨x', y', h', hQ, hx', -⟩)
      · exact absurd h0 ht
      · rw [Affine.Point.some.injEq] at hQ
        rw [hQ.1]
        exact of_weierstrass_power_series_lem_5 W ι hι hP ht hx'

end AuxNs3019
