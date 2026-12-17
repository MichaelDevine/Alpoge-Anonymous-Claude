module

public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

@[expose] public section

namespace AuxNs3019

open PowerSeries

private def auxDef_13562 {R : Type*} [CommRing R] (q₀ q₁ q₂ u₀ u₁ aux_sym_2424 : R) : R :=
  (u₀ - q₂ * u₁ + (q₂ ^ 2 - q₁) * aux_sym_2424) * ((u₀ - q₁ * aux_sym_2424) * u₀ - u₁ * (-q₀ * aux_sym_2424)) -
    (u₁ - q₂ * aux_sym_2424) * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * aux_sym_2424) * u₀ - u₁ * (-q₀ * u₁ + q₀ * q₂ * aux_sym_2424)) +
    aux_sym_2424 * ((-q₁ * u₁ + (q₁ * q₂ - q₀) * aux_sym_2424) * (-q₀ * aux_sym_2424) -
      (u₀ - q₁ * aux_sym_2424) * (-q₀ * u₁ + q₀ * q₂ * aux_sym_2424))

private theorem of_ring_hom_lem_211 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q₀ q₁ q₂ u₀ u₁ aux_sym_2424 : R) :
    f (auxDef_13562 q₀ q₁ q₂ u₀ u₁ aux_sym_2424) =
      auxDef_13562 (f q₀) (f q₁) (f q₂) (f u₀) (f u₁) (f aux_sym_2424) := by
  simp only [auxDef_13562, map_add, map_sub, map_mul, map_neg, map_pow]

private theorem aux_eq_lem_6848 {R : Type*} [CommRing R] (u₀ u₁ aux_sym_2424 : R) :
    auxDef_13562 0 0 0 u₀ u₁ aux_sym_2424 = u₀ ^ 3 := by
  simp only [auxDef_13562]; ring

private theorem aux_eq_zero_lem_2074 {R : Type*} [CommRing R]
    (t₁ t₂ t₃ d₁ d₂ d₃ c l' n' u₀ u₁ aux_sym_2424 : R)
    (h₂ : c * (d₁ + d₂ + d₃) - aux_sym_2424 * l' * (t₁ + t₂ + t₃) - (aux_sym_2424 * n' + u₁ * l') = 0)
    (h₁ : -c * (d₁ * (t₂ + t₃) + d₂ * (t₁ + t₃) + d₃ * (t₁ + t₂)) +
      aux_sym_2424 * l' * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) - (u₁ * n' + u₀ * l') = 0)
    (h₀ : c * (d₁ * t₂ * t₃ + d₂ * t₁ * t₃ + d₃ * t₁ * t₂) - aux_sym_2424 * l' * (t₁ * t₂ * t₃) -
      u₀ * n' = 0) :
    auxDef_13562 (-(t₁ * t₂ * t₃)) (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) (-(t₁ + t₂ + t₃)) u₀ u₁ aux_sym_2424 *
      (c * (d₁ * (u₀ + u₁ * t₂ + aux_sym_2424 * t₂ ^ 2) * (u₀ + u₁ * t₃ + aux_sym_2424 * t₃ ^ 2) +
        d₂ * (u₀ + u₁ * t₁ + aux_sym_2424 * t₁ ^ 2) * (u₀ + u₁ * t₃ + aux_sym_2424 * t₃ ^ 2) +
        d₃ * (u₀ + u₁ * t₁ + aux_sym_2424 * t₁ ^ 2) * (u₀ + u₁ * t₂ + aux_sym_2424 * t₂ ^ 2))) = 0 := by
  set q₂ := -(t₁ + t₂ + t₃) with hq₂
  set q₁ := t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hq₁
  set q₀ := -(t₁ * t₂ * t₃) with hq₀
  set res := (u₀ + u₁ * t₁ + aux_sym_2424 * t₁ ^ 2) * (u₀ + u₁ * t₂ + aux_sym_2424 * t₂ ^ 2) *
    (u₀ + u₁ * t₃ + aux_sym_2424 * t₃ ^ 2) with hres
  simp only [auxDef_13562]
  linear_combination
    (res * ((u₀ - q₁ * aux_sym_2424) * u₀ - u₁ * (-q₀ * aux_sym_2424))) * h₂ +
    (res * -((u₁ - q₂ * aux_sym_2424) * u₀ - aux_sym_2424 * (-q₀ * aux_sym_2424))) * h₁ +
    (res * ((u₁ - q₂ * aux_sym_2424) * u₁ - aux_sym_2424 * (u₀ - q₁ * aux_sym_2424))) * h₀

private theorem eq_of_power_series_lem_19 {A : Type} [CommRing A] (f g : A⟦X⟧) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

private theorem eq_of_power_series_lem_3 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 2) = 2 * f * derivative f := by
  rw [derivative_pow]; norm_num

private theorem eq_of_power_series_lem_6 {A : Type} [CommRing A] (f : A⟦X⟧) :
    derivative (f ^ 3) = 3 * f ^ 2 * derivative f := by
  rw [derivative_pow]; norm_num

private theorem power_series_eq_zero_lem_4 {A : Type} [CommRing A] : derivative (2 : A⟦X⟧) = 0 := by
  have h : (2 : A⟦X⟧) = ((2 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

private theorem power_series_eq_zero_lem_5 {A : Type} [CommRing A] : derivative (3 : A⟦X⟧) = 0 := by
  have h : (3 : A⟦X⟧) = ((3 : ℕ) : A⟦X⟧) := by norm_num
  rw [h, Derivation.map_natCast]

theorem aux_lem_15529 : weierstrassPowerSeriesDef_7 := by
  intro A _ W P Q S φ ψ hP hQ hS hcol hφ hψ
  obtain ⟨l, n, h_step_17229, hPl, hQl, h_step_16026, hV₂, hV₁, h_step_47763⟩ := hcol
  refine ⟨by simp [hφ.1, hψ.1], ?_⟩
  have aux_sym_1930 : constantCoeff n = 0 := by
    have h := congrArg constantCoeff hPl
    simpa [hP.2.1, hP.1, h_step_17229] using h.symm
  obtain ⟨u₀, h_step_22970⟩ : ∃ u : A⟦X⟧, u = 1 - 2 * C W.a₃ * n - 3 * C W.a₆ * n ^ 2 := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u : A⟦X⟧,
      u = -C W.a₁ - 2 * C W.a₃ * l - 2 * C W.a₄ * n - 6 * C W.a₆ * l * n := ⟨_, rfl⟩
  obtain ⟨aux_sym_2424, hu₂⟩ : ∃ u : A⟦X⟧, u = -C W.a₂ - 2 * C W.a₄ * l - 3 * C W.a₆ * l ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ u : A⟦X⟧, u = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  have hU : ∀ R : A⟦X⟧ × A⟦X⟧, R.2 = l * R.1 + n →
      weierstrassPowerSeriesDef_11 W R = u₀ + u₁ * R.1 + aux_sym_2424 * R.1 ^ 2 := by
    intro R hR
    rw [weierstrassPowerSeriesDef_11, hR, h_step_22970, hu₁, hu₂]; ring
  have hunit : ∀ R : A⟦X⟧ × A⟦X⟧, weierstrassPowerSeriesDef_6 W R → IsUnit (weierstrassPowerSeriesDef_11 W R) := by
    intro R hR
    rw [isUnit_iff_constantCoeff]
    simp [weierstrassPowerSeriesDef_11, hR.1, hR.2.1]
  have hcu : IsUnit c := by
    rw [isUnit_iff_constantCoeff, hc]
    simp [h_step_17229]
  have aux_sym_6395 : IsUnit (auxDef_13562 (-(P.1 * Q.1 * S.1)) (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1)
      (-(P.1 + Q.1 + S.1)) u₀ u₁ aux_sym_2424) := by
    rw [isUnit_iff_constantCoeff, of_ring_hom_lem_211]
    simp [hP.1, hQ.1, hS.1, h_step_22970, aux_sym_1930, aux_eq_lem_6848]
  have h_step_39469 := congrArg (fun f => derivative f) hV₂
  have h_step_684 := congrArg (fun f => derivative f) hV₁
  have h_step_25606 := congrArg (fun f => derivative f) h_step_47763
  simp only [eq_of_power_series_lem_19, eq_of_power_series_lem_3, eq_of_power_series_lem_6, map_add, map_sub, map_neg,
    derivative_C, power_series_eq_zero_lem_4, power_series_eq_zero_lem_5, derivative_one] at h_step_39469 h_step_684 h_step_25606
  have h₂ : c * (derivative P.1 + derivative Q.1 + derivative S.1) -
      aux_sym_2424 * derivative l * (P.1 + Q.1 + S.1) - (aux_sym_2424 * derivative n + u₁ * derivative l) = 0 := by
    rw [hc, hu₁, hu₂]; linear_combination h_step_39469
  have h₁ : -c * (derivative P.1 * (Q.1 + S.1) + derivative Q.1 * (P.1 + S.1) +
      derivative S.1 * (P.1 + Q.1)) + aux_sym_2424 * derivative l * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) -
      (u₁ * derivative n + u₀ * derivative l) = 0 := by
    rw [hc, h_step_22970, hu₁, hu₂]; linear_combination h_step_684
  have h₀ : c * (derivative P.1 * Q.1 * S.1 + derivative Q.1 * P.1 * S.1 +
      derivative S.1 * P.1 * Q.1) - aux_sym_2424 * derivative l * (P.1 * Q.1 * S.1) -
      u₀ * derivative n = 0 := by
    rw [hc, h_step_22970, hu₂]; linear_combination h_step_25606
  have hsum := aux_eq_zero_lem_2074 P.1 Q.1 S.1 (derivative P.1) (derivative Q.1)
    (derivative S.1) c (derivative l) (derivative n) u₀ u₁ aux_sym_2424 h₂ h₁ h₀
  rw [aux_sym_6395.mul_right_eq_zero, hcu.mul_right_eq_zero] at hsum
  have e₁ := hφ.2
  have e₂ := hψ.2
  rw [hU P hPl] at e₁
  rw [hU Q hQl] at e₂
  have h_step_32599 := hunit P hP
  have h_step_37183 := hunit Q hQ
  rw [hU P hPl] at h_step_32599
  rw [hU Q hQl] at h_step_37183
  rw [hU S h_step_16026]
  apply (h_step_32599.mul h_step_37183).mul_left_cancel
  rw [map_sub, map_neg]
  linear_combination -((u₀ + u₁ * Q.1 + aux_sym_2424 * Q.1 ^ 2) * (u₀ + u₁ * S.1 + aux_sym_2424 * S.1 ^ 2)) * e₁ -
    ((u₀ + u₁ * P.1 + aux_sym_2424 * P.1 ^ 2) * (u₀ + u₁ * S.1 + aux_sym_2424 * S.1 ^ 2)) * e₂ - hsum

end AuxNs3019
