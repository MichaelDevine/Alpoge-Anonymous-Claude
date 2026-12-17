module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def weierstrassPowerSeriesDef_2 (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma eq_zero_of_weierstrass_power_series_lem (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (weierstrassPowerSeriesDef_2 W t w) = 0 := by
  simp [weierstrassPowerSeriesDef_2, ht, hw]

private lemma of_weierstrass_power_series_lem_14 (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ weierstrassPowerSeriesDef_2 W t w - weierstrassPowerSeriesDef_2 W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : weierstrassPowerSeriesDef_2 W t w - weierstrassPowerSeriesDef_2 W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [weierstrassPowerSeriesDef_2]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma eq_zero_of_power_series_lem_3 {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma eq_zero_of_weierstrass_power_series_lem_2 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((weierstrassPowerSeriesDef_2 W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact eq_zero_of_weierstrass_power_series_lem W ht ih

private lemma of_weierstrass_power_series_lem_12 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (weierstrassPowerSeriesDef_2 W t)^[k + 1] 0 - (weierstrassPowerSeriesDef_2 W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := of_weierstrass_power_series_lem_14 W ht (eq_zero_of_weierstrass_power_series_lem_2 W ht (k + 1))
      (eq_zero_of_weierstrass_power_series_lem_2 W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma of_weierstrass_power_series_lem_2 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (aux_sym_9143 : k ≤ m) :
    X ^ k ∣ (weierstrassPowerSeriesDef_2 W t)^[m] 0 - (weierstrassPowerSeriesDef_2 W t)^[k] 0 := by
  induction m, aux_sym_9143 using Nat.le_induction with
  | base => simp
  | succ m aux_sym_9143 ih =>
    have hs : (weierstrassPowerSeriesDef_2 W t)^[m + 1] 0 - (weierstrassPowerSeriesDef_2 W t)^[k] 0 =
        ((weierstrassPowerSeriesDef_2 W t)^[m + 1] 0 - (weierstrassPowerSeriesDef_2 W t)^[m] 0) +
          ((weierstrassPowerSeriesDef_2 W t)^[m] 0 - (weierstrassPowerSeriesDef_2 W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X aux_sym_9143).trans (of_weierstrass_power_series_lem_12 W ht m)) ih

private noncomputable def weierstrassPowerSeriesCoeffDef_3 (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((weierstrassPowerSeriesDef_2 W t)^[n + 1] 0)

private lemma of_weierstrass_power_series_lem_9 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ weierstrassPowerSeriesCoeffDef_3 W t - (weierstrassPowerSeriesDef_2 W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (of_weierstrass_power_series_lem_2 W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, weierstrassPowerSeriesCoeffDef_3, coeff_mk, ← h, sub_self]

private lemma eq_zero_of_weierstrass_power_series_lem_5 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (weierstrassPowerSeriesCoeffDef_3 W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, weierstrassPowerSeriesCoeffDef_3, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact eq_zero_of_weierstrass_power_series_lem_2 W ht 1

private lemma eq_of_weierstrass_power_series_lem_8 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : weierstrassPowerSeriesDef_2 W t (weierstrassPowerSeriesCoeffDef_3 W t) = weierstrassPowerSeriesCoeffDef_3 W t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_power_series_lem_3 fun n => ?_
  have h₁ := of_weierstrass_power_series_lem_14 W ht (eq_zero_of_weierstrass_power_series_lem_5 W ht)
    (eq_zero_of_weierstrass_power_series_lem_2 W ht n) (of_weierstrass_power_series_lem_9 W ht n)
  have h₂ := of_weierstrass_power_series_lem_9 W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : weierstrassPowerSeriesDef_2 W t (weierstrassPowerSeriesCoeffDef_3 W t) - weierstrassPowerSeriesCoeffDef_3 W t =
      (weierstrassPowerSeriesDef_2 W t (weierstrassPowerSeriesCoeffDef_3 W t) - weierstrassPowerSeriesDef_2 W t ((weierstrassPowerSeriesDef_2 W t)^[n] 0)) -
        (weierstrassPowerSeriesCoeffDef_3 W t - weierstrassPowerSeriesDef_2 W t ((weierstrassPowerSeriesDef_2 W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma eq_of_weierstrass_power_series_lem_3 (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = weierstrassPowerSeriesDef_2 W t w) (hf' : w' = weierstrassPowerSeriesDef_2 W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_power_series_lem_3 fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := of_weierstrass_power_series_lem_14 W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem aux_lem_30712 : weierstrassPowerSeriesDef := by
  intro A _ W t ht
  refine ⟨weierstrassPowerSeriesCoeffDef_3 W t, ⟨ht, eq_zero_of_weierstrass_power_series_lem_5 W ht,
    (eq_of_weierstrass_power_series_lem_8 W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact eq_of_weierstrass_power_series_lem_3 W ht hw (eq_zero_of_weierstrass_power_series_lem_5 W ht) hf
    (eq_of_weierstrass_power_series_lem_8 W ht).symm

end AuxNs3019
