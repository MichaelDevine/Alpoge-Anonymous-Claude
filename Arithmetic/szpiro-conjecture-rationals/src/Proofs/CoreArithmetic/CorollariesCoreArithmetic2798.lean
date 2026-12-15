module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

@[expose] public section

namespace Corollaries

open PowerSeries

private def coreArithmeticDef_2798 {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ tensorLiouvilleDef_56 : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * tensorLiouvilleDef_56) * ((u₀ - q₁ * tensorLiouvilleDef_56) * u₀ - u₁ * (-q₀ * tensorLiouvilleDef_56)) -
    (u₁ - q₂ * tensorLiouvilleDef_56) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * tensorLiouvilleDef_56) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * tensorLiouvilleDef_56)) +
    tensorLiouvilleDef_56 * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * tensorLiouvilleDef_56) * (-q₀ * tensorLiouvilleDef_56) -
      (u₀ - q₁ * tensorLiouvilleDef_56) * (-q₀ * u₁ + q₀ * q₂ * tensorLiouvilleDef_56))

private theorem core_arithmetic_eq_lem_24090 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ tensorLiouvilleDef_56 : R) :
    f (coreArithmeticDef_2798 q₀ q₁ q₂ u₀ u₁ tensorLiouvilleDef_56) =
      coreArithmeticDef_2798 (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f tensorLiouvilleDef_56) := by
  simp only [coreArithmeticDef_2798, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem core_arithmetic_eq_lem_10650 {R : Type*} [CommRing R] (u₀ u₁ tensorLiouvilleDef_56 : R) :
    coreArithmeticDef_2798 0 0 0 u₀ u₁ tensorLiouvilleDef_56 = u₀ ^ 3 := by
  simp only [coreArithmeticDef_2798]; ring

private theorem core_arithmetic_prop_lem_3756 {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ tensorLiouvilleDef_56 : R)
    (h₂ : c * (d₁ + d₂ + d₃) - tensorLiouvilleDef_56 * l' * (t₁ + t₂ + t₃) - (tensorLiouvilleDef_56 * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      tensorLiouvilleDef_56 * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - tensorLiouvilleDef_56 * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    coreArithmeticDef_2798 (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ tensorLiouvilleDef_56 *
      (c * (d₁ * (u₀ + u₁ * t₂ + tensorLiouvilleDef_56 * t₂ ^ 2) * (u₀ + u₁ * t₃ + tensorLiouvilleDef_56 * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + tensorLiouvilleDef_56 * t₁ ^ 2) * (u₀ + u₁ * t₃ + tensorLiouvilleDef_56 * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + tensorLiouvilleDef_56 * t₁ ^ 2) * (u₀ + u₁ * t₂ + tensorLiouvilleDef_56 * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + tensorLiouvilleDef_56 * t₁ ^ 2) * (u₀ + u₁ * t₂ + tensorLiouvilleDef_56 * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + tensorLiouvilleDef_56 * t₃ ^ 2) with hres
  simp only [coreArithmeticDef_2798]
  linear_combination
    (res * ((u₀ - q₁ * tensorLiouvilleDef_56) * u₀ - u₁ * (-q₀ * tensorLiouvilleDef_56))) * h₂ +
    (res * -((u₁ - q₂ * tensorLiouvilleDef_56) * u₀ - tensorLiouvilleDef_56 * (-q₀ * tensorLiouvilleDef_56))) * h₁ +
    (res * ((u₁ - q₂ * tensorLiouvilleDef_56) * u₁ - tensorLiouvilleDef_56 * (u₀ - q₁ * tensorLiouvilleDef_56))) * h₀

private theorem deriv_eq_lem_642 {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem deriv_eq_lem_88 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem deriv_eq_lem_296 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem deriv_eq_zero_lem_66 {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem deriv_eq_zero_lem_132 {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem core_arithmetic_eq_lem_11984 : AbelianHeightsStruct136 := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, h_ne_zero_hyp_608, hPl, hQl, h_step_hyp_18126, hV₂, hV₁, h_step_hyp_53970⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have core_arithmetic_le_lem_1142 : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, h_ne_zero_hyp_608] using h.symm
  obtain ⟨u₀, h_ne_zero_hyp_810⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨tensorLiouvilleDef_56, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      abelianHeightsDef_640 W R = u₀ + u₁ * R.1 + tensorLiouvilleDef_56 * R.1 ^ 2 := by
    intro R hR
    rw [abelianHeightsDef_640, hR, h_ne_zero_hyp_810, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, IsAbelianHeightsEqZeroPred10 W R → IsUnit (abelianHeightsDef_640 W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [abelianHeightsDef_640, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [h_ne_zero_hyp_608]
  have diff_det_eq_of_matrix_lem_6 : IsUnit (coreArithmeticDef_2798 (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ tensorLiouvilleDef_56) := by
    rw [isUnit_iff_constantCoeff, core_arithmetic_eq_lem_24090]
    simp [hP.1, hQ.1, hS.1, h_ne_zero_hyp_810, core_arithmetic_le_lem_1142, core_arithmetic_eq_lem_10650]
  have h_deriv_eq_hyp_26 := congrArg (fun f => derivative f) hV₂
  have h_deriv_eq_hyp := congrArg (fun f => derivative f) hV₁
  have h_deriv_eq_hyp_18 := congrArg (fun f => derivative f) h_step_hyp_53970
  simp only [deriv_eq_lem_642, deriv_eq_lem_88, deriv_eq_lem_296, map_add, map_sub, map_neg,
    derivative_C, deriv_eq_zero_lem_66, deriv_eq_zero_lem_132, derivative_one] at h_deriv_eq_hyp_26 h_deriv_eq_hyp h_deriv_eq_hyp_18
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      tensorLiouvilleDef_56 * derivative l * (P.1 + Q.1 + S.1) - (tensorLiouvilleDef_56 * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination h_deriv_eq_hyp_26
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + tensorLiouvilleDef_56 * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, h_ne_zero_hyp_810, hu₁, hu₂]; linear_combination h_deriv_eq_hyp
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - tensorLiouvilleDef_56 * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, h_ne_zero_hyp_810, hu₂]; linear_combination h_deriv_eq_hyp_18
  have hsum := core_arithmetic_prop_lem_3756 P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ tensorLiouvilleDef_56 h₂ h₁ h₀
  rw [diff_det_eq_of_matrix_lem_6.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have h_val_hyp_196 := hunit P hP
  have h_step_hyp_42156 := hunit Q hQ
  rw [hU P hPl] at h_val_hyp_196
  rw [hU Q hQl] at h_step_hyp_42156
  rw [hU S h_step_hyp_18126]
  apply (h_val_hyp_196.mul h_step_hyp_42156).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + tensorLiouvilleDef_56 * Q.1 ^ 2) * (u₀ + u₁ * S.1 + tensorLiouvilleDef_56 * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + tensorLiouvilleDef_56 * P.1 ^ 2) * (u₀ + u₁ * S.1 + tensorLiouvilleDef_56 * S.1 ^ 2)) * e₂ - hsum

end Corollaries
