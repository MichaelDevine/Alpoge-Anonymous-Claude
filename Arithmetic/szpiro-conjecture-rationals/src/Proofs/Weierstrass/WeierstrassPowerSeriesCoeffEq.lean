module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

private theorem coeff_eq_of_power_series_lem {m : ℕ} {f g : K⟦X⟧} (hf : X ^ m ∣ f)
    (hg : constantCoeff g = 1) : coeff m (f * g) = coeff m f := by
  obtain ⟨s, rfl⟩ := hf
  rw [mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [hg]

private theorem of_power_series_lem_5 {m : ℕ} {f : K⟦X⟧} (hf : X ^ (m + 1) ∣ f) :
    X ^ m ∣ d⁄dX f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro j hj
  rw [coeff_derivative, hf (j + 1) (by omega), zero_mul]

private theorem eq_of_weierstrass_power_series_lem_2 {W : WeierstrassCurve K} {P : K⟦X⟧ × K⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) : constantCoeff (weierstrassPowerSeriesDef_11 W P) = 1 := by
  simp [weierstrassPowerSeriesDef_11, hP.1, hP.2.1]

private theorem of_weierstrass_power_series_lem_16 {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) (hQ : weierstrassPowerSeriesDef_6 W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
    X ^ n ∣ P.2 - Q.2 := by
  have key : (P.2 - Q.2) * (1 - (C W.a₁ * Q.1 + C W.a₂ * Q.1 ^ 2 + C W.a₃ * (P.2 + Q.2) +
      C W.a₄ * Q.1 * (P.2 + Q.2) + C W.a₆ * (P.2 ^ 2 + P.2 * Q.2 + Q.2 ^ 2))) =
      (P.1 - Q.1) * (P.1 ^ 2 + P.1 * Q.1 + Q.1 ^ 2 + C W.a₁ * P.2 +
        C W.a₂ * (P.1 + Q.1) * P.2 + C W.a₄ * P.2 ^ 2) := by
    linear_combination hP.2.2 - hQ.2.2
  have hu : IsUnit (1 - (C W.a₁ * Q.1 + C W.a₂ * Q.1 ^ 2 + C W.a₃ * (P.2 + Q.2) +
      C W.a₄ * Q.1 * (P.2 + Q.2) + C W.a₆ * (P.2 ^ 2 + P.2 * Q.2 + Q.2 ^ 2))) := by
    rw [isUnit_iff_constantCoeff]
    simp [hP.2.1, hQ.1, hQ.2.1]
  exact hu.dvd_mul_right.mp (key ▸ dvd_mul_of_dvd_left h _)

private theorem of_weierstrass_power_series_lem_8 {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : weierstrassPowerSeriesDef_6 W P) (hQ : weierstrassPowerSeriesDef_6 W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
    X ^ n ∣ weierstrassPowerSeriesDef_11 W P - weierstrassPowerSeriesDef_11 W Q := by
  have key : weierstrassPowerSeriesDef_11 W P - weierstrassPowerSeriesDef_11 W Q =
      (P.1 - Q.1) * (-C W.a₁ - C W.a₂ * (P.1 + Q.1) - 2 * C W.a₄ * P.2) +
        (P.2 - Q.2) * (-2 * C W.a₃ - 2 * C W.a₄ * Q.1 - 3 * C W.a₆ * (P.2 + Q.2)) := by
    simp only [weierstrassPowerSeriesDef_11]
    ring
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (of_weierstrass_power_series_lem_16 hP hQ h) _)

private theorem coeff_eq_of_weierstrass_power_series_lem_2 [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) (hQ : weierstrassPowerSeriesDef_6 W Q) (hφ : weierstrassPowerSeriesDef_4 W P φ)
    (hψ : weierstrassPowerSeriesDef_4 W Q ψ) (m : ℕ) (h : X ^ (m + 1) ∣ P.1 - Q.1) :
    coeff (m + 1) (P.1 - Q.1) = coeff (m + 1) (φ - ψ) := by
  have hu := of_weierstrass_power_series_lem_8 hP hQ h
  have hc := eq_of_weierstrass_power_series_lem_2 hP
  have hE : d⁄dX (φ - ψ) * weierstrassPowerSeriesDef_11 W P =
      d⁄dX (P.1 - Q.1) - d⁄dX ψ * (weierstrassPowerSeriesDef_11 W P - weierstrassPowerSeriesDef_11 W Q) := by
    rw [map_sub, map_sub]
    linear_combination hφ.2 - hψ.2
  have hR : X ^ m ∣ d⁄dX (P.1 - Q.1) - d⁄dX ψ * (weierstrassPowerSeriesDef_11 W P - weierstrassPowerSeriesDef_11 W Q) :=
    dvd_sub (of_power_series_lem_5 h)
      (dvd_mul_of_dvd_right ((pow_dvd_pow X m.le_succ).trans hu) _)
  have hunit : IsUnit (weierstrassPowerSeriesDef_11 W P) := by
    rw [isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have h_step_24047 : X ^ m ∣ d⁄dX (φ - ψ) := hunit.dvd_mul_right.mp (hE ▸ hR)
  have aux_sym_6647 : coeff m (d⁄dX ψ * (weierstrassPowerSeriesDef_11 W P - weierstrassPowerSeriesDef_11 W Q)) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hu _) m (Nat.lt_succ_self m)
  have key := coeff_eq_of_power_series_lem h_step_24047 hc
  rw [hE, map_sub, aux_sym_6647, sub_zero, coeff_derivative, coeff_derivative] at key
  exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) key

private theorem coeff_eq_of_weierstrass_power_series_lem [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) (hQ : weierstrassPowerSeriesDef_6 W Q) (hφ : weierstrassPowerSeriesDef_4 W P φ)
    (hψ : weierstrassPowerSeriesDef_4 W Q ψ) (n : ℕ) (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ := by
  cases n with
  | zero => simp [hP.1, hQ.1, hφ.1, hψ.1]
  | succ m =>
    have hd : X ^ (m + 1) ∣ P.1 - Q.1 :=
      X_pow_dvd_iff.mpr fun j hj => by rw [map_sub, h j hj, sub_self]
    simpa only [map_sub] using coeff_eq_of_weierstrass_power_series_lem_2 hP hQ hφ hψ m hd

private theorem exists_of_weierstrass_power_series_lem [CharZero K] {W : WeierstrassCurve K}
    {P : K⟦X⟧ × K⟦X⟧} (hP : weierstrassPowerSeriesDef_6 W P) : ∃! φ, weierstrassPowerSeriesDef_4 W P φ := by
  have hc := eq_of_weierstrass_power_series_lem_2 hP
  have aux_sym_8036 : constantCoeff (weierstrassPowerSeriesDef_11 W P) ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  have hu0 : weierstrassPowerSeriesDef_11 W P ≠ 0 := fun h0 => by simp [h0] at hc
  set φ₀ : K⟦X⟧ := mk fun n => if n = 0 then 0 else
    coeff (n - 1) (d⁄dX P.1 * (weierstrassPowerSeriesDef_11 W P)⁻¹) / n with hφ₀
  have h0 : constantCoeff φ₀ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ₀, coeff_mk]
    simp
  have hD : d⁄dX φ₀ = d⁄dX P.1 * (weierstrassPowerSeriesDef_11 W P)⁻¹ := by
    ext j
    simp only [hφ₀, coeff_derivative, coeff_mk, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_succ]
    exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j)
  refine ⟨φ₀, ⟨h0, ?_⟩, fun ψ hψ => ?_⟩
  · rw [hD, mul_assoc, PowerSeries.inv_mul_cancel _ aux_sym_8036, mul_one]
  · refine derivative.ext (mul_right_cancel₀ hu0 ?_) ?_
    · rw [hψ.2, hD, mul_assoc, PowerSeries.inv_mul_cancel _ aux_sym_8036, mul_one]
    · rw [hψ.1, h0]

theorem aux_lem_31879 : weierstrassCoeffDef := by
  intro K _ _ W
  refine ⟨fun P hP => exists_of_weierstrass_power_series_lem hP, fun P Q φ ψ hP hQ hφ hψ n => ?_⟩
  have L := coeff_eq_of_weierstrass_power_series_lem hP hQ hφ hψ
  refine ⟨⟨fun h j hj => ?_, fun h j hj => ?_⟩, L n⟩
  · have hj' := L j fun i hi => h i (hi.trans hj)
    rw [h j hj, sub_self] at hj'
    exact sub_eq_zero.mp hj'.symm
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hj' := L j fun i hi => ih i hi (hi.trans hj)
      rw [h j hj, sub_self] at hj'
      exact sub_eq_zero.mp hj'

end AuxNs3019
