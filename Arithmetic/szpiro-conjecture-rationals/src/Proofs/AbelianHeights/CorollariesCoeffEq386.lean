module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

private theorem coeff_eq_lem_386 {m : ℕ} {f g : K⟦X⟧} (hf : X ^ m ∣ f)
    (hg : constantCoeff g = 1) : coeff m (f * g) = coeff m f := by
  obtain ⟨s, rfl⟩ := hf
  rw [mul_assoc, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [hg]

private theorem deriv_dvd_lem_6 {m : ℕ} {f : K⟦X⟧} (hf : X ^ (m + 1) ∣ f) :
    X ^ m ∣ d⁄dX f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro j hj
  rw [coeff_derivative, hf (j + 1) (by omega), zero_mul]

private theorem abelian_heights_eq_lem_948 {W : WeierstrassCurve K} {P : K⟦X⟧ × K⟦X⟧}
    (hP : IsAbelianHeightsEqZeroPred10 W P) : constantCoeff (abelianHeightsDef_640 W P) = 1 := by
  simp [abelianHeightsDef_640, hP.1, hP.2.1]

private theorem abelian_heights_dvd_lem_206 {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : IsAbelianHeightsEqZeroPred10 W P) (hQ : IsAbelianHeightsEqZeroPred10 W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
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

private theorem abelian_heights_dvd_lem_102 {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    (hP : IsAbelianHeightsEqZeroPred10 W P) (hQ : IsAbelianHeightsEqZeroPred10 W Q) {n : ℕ} (h : X ^ n ∣ P.1 - Q.1) :
    X ^ n ∣ abelianHeightsDef_640 W P - abelianHeightsDef_640 W Q := by
  have key : abelianHeightsDef_640 W P - abelianHeightsDef_640 W Q =
      (P.1 - Q.1) * (-C W.a₁ - C W.a₂ * (P.1 + Q.1) - 2 * C W.a₄ * P.2) +
        (P.2 - Q.2) * (-2 * C W.a₃ - 2 * C W.a₄ * Q.1 - 3 * C W.a₆ * (P.2 + Q.2)) := by
    simp only [abelianHeightsDef_640]
    ring
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (abelian_heights_dvd_lem_206 hP hQ h) _)

private theorem coeff_eq_lem_584 [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : IsAbelianHeightsEqZeroPred10 W P) (hQ : IsAbelianHeightsEqZeroPred10 W Q) (hφ : IsDerivEqZeroPred4 W P φ)
    (hψ : IsDerivEqZeroPred4 W Q ψ) (m : ℕ) (h : X ^ (m + 1) ∣ P.1 - Q.1) :
    coeff (m + 1) (P.1 - Q.1) = coeff (m + 1) (φ - ψ) := by
  have hu := abelian_heights_dvd_lem_102 hP hQ h
  have hc := abelian_heights_eq_lem_948 hP
  have hE : d⁄dX (φ - ψ) * abelianHeightsDef_640 W P =
      d⁄dX (P.1 - Q.1) - d⁄dX ψ * (abelianHeightsDef_640 W P - abelianHeightsDef_640 W Q) := by
    rw [map_sub, map_sub]
    linear_combination hφ.2 - hψ.2
  have hR : X ^ m ∣ d⁄dX (P.1 - Q.1) - d⁄dX ψ * (abelianHeightsDef_640 W P - abelianHeightsDef_640 W Q) :=
    dvd_sub (deriv_dvd_lem_6 h)
      (dvd_mul_of_dvd_right ((pow_dvd_pow X m.le_succ).trans hu) _)
  have hunit : IsUnit (abelianHeightsDef_640 W P) := by
    rw [isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have h_tot_deg_le_hyp_34 : X ^ m ∣ d⁄dX (φ - ψ) := hunit.dvd_mul_right.mp (hE ▸ hR)
  have witt_subspace_eq_zero_lem_174 : coeff m (d⁄dX ψ * (abelianHeightsDef_640 W P - abelianHeightsDef_640 W Q)) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hu _) m (Nat.lt_succ_self m)
  have key := coeff_eq_lem_386 h_tot_deg_le_hyp_34 hc
  rw [hE, map_sub, witt_subspace_eq_zero_lem_174, sub_zero, coeff_derivative, coeff_derivative] at key
  exact mul_right_cancel₀ (Nat.cast_add_one_ne_zero m) key

private theorem coeff_eq_lem_488 [CharZero K] {W : WeierstrassCurve K} {P Q : K⟦X⟧ × K⟦X⟧}
    {φ ψ : K⟦X⟧} (hP : IsAbelianHeightsEqZeroPred10 W P) (hQ : IsAbelianHeightsEqZeroPred10 W Q) (hφ : IsDerivEqZeroPred4 W P φ)
    (hψ : IsDerivEqZeroPred4 W Q ψ) (n : ℕ) (h : ∀ j < n, coeff j P.1 = coeff j Q.1) :
    coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ := by
  cases n with
  | zero => simp [hP.1, hQ.1, hφ.1, hψ.1]
  | succ m =>
    have hd : X ^ (m + 1) ∣ P.1 - Q.1 :=
      X_pow_dvd_iff.mpr fun j hj => by rw [map_sub, h j hj, sub_self]
    simpa only [map_sub] using coeff_eq_lem_584 hP hQ hφ hψ m hd

private theorem abelian_heights_exists_lem_72 [CharZero K] {W : WeierstrassCurve K}
    {P : K⟦X⟧ × K⟦X⟧} (hP : IsAbelianHeightsEqZeroPred10 W P) : ∃! φ, IsDerivEqZeroPred4 W P φ := by
  have hc := abelian_heights_eq_lem_948 hP
  have coeff_ne_zero_of_val_lem : constantCoeff (abelianHeightsDef_640 W P) ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  have hu0 : abelianHeightsDef_640 W P ≠ 0 := fun h0 => by simp [h0] at hc
  set φ₀ : K⟦X⟧ := mk fun n => if n = 0 then 0 else
    coeff (n - 1) (d⁄dX P.1 * (abelianHeightsDef_640 W P)⁻¹) / n with hφ₀
  have h0 : constantCoeff φ₀ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφ₀, coeff_mk]
    simp
  have hD : d⁄dX φ₀ = d⁄dX P.1 * (abelianHeightsDef_640 W P)⁻¹ := by
    ext j
    simp only [hφ₀, coeff_derivative, coeff_mk, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_succ]
    exact div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero j)
  refine ⟨φ₀, ⟨h0, ?_⟩, fun ψ hψ => ?_⟩
  · rw [hD, mul_assoc, PowerSeries.inv_mul_cancel _ coeff_ne_zero_of_val_lem, mul_one]
  · refine derivative.ext (mul_right_cancel₀ hu0 ?_) ?_
    · rw [hψ.2, hD, mul_assoc, PowerSeries.inv_mul_cancel _ coeff_ne_zero_of_val_lem, mul_one]
    · rw [hψ.1, h0]

theorem abelian_heights_eq_lem_3100 : CoeffStruct14 := by
  intro K _ _ W
  refine ⟨fun P hP => abelian_heights_exists_lem_72 hP, fun P Q φ ψ hP hQ hφ hψ n => ?_⟩
  have L := coeff_eq_lem_488 hP hQ hφ hψ
  refine ⟨⟨fun h j hj => ?_, fun h j hj => ?_⟩, L n⟩
  · have hj' := L j fun i hi => h i (hi.trans hj)
    rw [h j hj, sub_self] at hj'
    exact sub_eq_zero.mp hj'.symm
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hj' := L j fun i hi => ih i hi (hi.trans hj)
      rw [h j hj, sub_self] at hj'
      exact sub_eq_zero.mp hj'

end Corollaries
