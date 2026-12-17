module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.SqrtFinsetNs2

theorem sqrt_sum_le_of_finset_lem {ι : Type} (S : Finset ι) (wt aux_sym_10448 : ι → ℝ) {T β N z ε aux_sym_9065 aux_sym_8248 E₀ h_step_42186 : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (aux_sym_10160 : 1 ≤ aux_sym_9065) (h_step_45000 : aux_sym_9065 ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (h_step_15309 : 1 ≤ h_step_42186) (h_step_18726 : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (aux_sym_4595 : ∀ p ∈ S, 0 ≤ aux_sym_10448 p)
    (h_step_8988 : 0 ≤ E₀) (h_step_35869 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (h_step_42186 * N)) (h_step_50071 : 0 ≤ aux_sym_8248)
    (h_step_50472 : aux_sym_8248 ≤ ∑ p ∈ S, wt p * (min (aux_sym_10448 p) (β * T) * Real.sqrt (h_step_42186 * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * aux_sym_8248 + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + 1 / T ^ 20) * Real.sqrt (h_step_42186 * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * aux_sym_8248 ≤
      N * ∑ p ∈ S, wt p * (h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * Real.sqrt z + β / T ^ 3)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_35407 : 0 ≤ aux_sym_9065 := by linarith
  have h_step_4401 : aux_sym_9065 ^ 2 ≤ T := (pow_le_pow_right₀ aux_sym_10160 (by norm_num : 2 ≤ 10)).trans h_step_45000
  have h_step_26071 : aux_sym_9065 ≤ T := by
    have : aux_sym_9065 ≤ aux_sym_9065 ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ h_step_42186 * N := by nlinarith
  have h_step_38307 : 0 ≤ h_step_42186 * N := by linarith
  have aux_sym_4153 : 1 ≤ Real.sqrt (h_step_42186 * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have aux_sym_2090 : Real.sqrt (h_step_42186 * N) ^ 2 = h_step_42186 * N := Real.sq_sqrt h_step_38307
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have h_step_53037 : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq aux_sym_4786.le
  have hsq : Real.sqrt (h_step_42186 * N * z) = Real.sqrt (h_step_42186 * N) * Real.sqrt z := Real.sqrt_mul h_step_38307 z
  rw [hsq] at h_step_50472
  rw [one_div]
  have h_step_35489 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ aux_sym_9572 hk
  have h_step_19533 : 1 ≤ T ^ k := one_le_pow₀ aux_sym_9572
  have h_step_41701 : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) h_step_35489 5
  have h_step_37307 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ h_step_19533 (by norm_num)
  have h_step_33499 : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) h_step_41701
  have h_step_44505 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) h_step_37307
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have aux_sym_6035 : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (h_step_42186 * N) with h_step_6211
  set s := Real.sqrt z with h_step_18713
  set u := (T ^ 20)⁻¹ with h_step_24134
  set F := ((T ^ k) ^ 5)⁻¹ with h_step_23018
  set δ := ((T ^ k) ^ 20)⁻¹ with h_step_15496
  have ha0 : 0 ≤ a := by linarith
  have h_step_24143 : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have aux_sym_10106 : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right h_step_24143 aux_sym_10106
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F ≤ 430 * T * u := by
    have e1 : aux_sym_9065 * δ ≤ T * u := mul_le_mul h_step_26071 (h_step_44505.trans h_step_33499) aux_sym_6035 aux_sym_4786.le
    have e2 : aux_sym_9065 ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right h_step_4401 hu0.le
    have aux_sym_7858 : aux_sym_9065 * F ≤ T * u := mul_le_mul h_step_26071 h_step_33499 hF0 aux_sym_4786.le
    linarith
  have h_step_54353 : 0 ≤ 340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F := by
    have := mul_nonneg h_step_35407 aux_sym_6035
    have := mul_nonneg (sq_nonneg aux_sym_9065) hu0.le
    have := mul_nonneg h_step_35407 hF0
    linarith
  have h_step_50073 : (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 5 ≤ 1 := by
    calc (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have h_step_9509 : (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 2 * T ^ 3
        = (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 5 := by ring
      _ ≤ 1 := h_step_50073
  have h_step_20630 : 30 * δ + 80 * aux_sym_9065 ^ 2 * u * a + 310 * aux_sym_9065 * δ + 10 * aux_sym_9065 * E₀ ≤
      (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * a := by
    have r1 := mul_nonneg aux_sym_6035 (sub_nonneg.2 aux_sym_10160)
    have r2 := mul_nonneg (mul_nonneg h_step_35407 aux_sym_6035) (sub_nonneg.2 aux_sym_4153)
    have aux_sym_1252 : aux_sym_9065 * E₀ ≤ aux_sym_9065 * (F * a) := mul_le_mul_of_nonneg_left h_step_35869 h_step_35407
    nlinarith
  have h_step_12338 : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ aux_sym_10448 p → m ≤ β * T →
      (30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 aux_sym_3668
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * aux_sym_9065 ^ 2 * ε * (h_step_42186 * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) h_step_38307) hs0
    have aux_sym_918 : 80 * aux_sym_9065 ^ 2 * ε * a * (m * (a * s)) ≤ N * h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s) := by
      calc 80 * aux_sym_9065 ^ 2 * ε * a * (m * (a * s)) = (80 * aux_sym_9065 ^ 2 * ε * (h_step_42186 * N) * s) * m := by
            rw [← aux_sym_2090]; ring
        _ ≤ (80 * aux_sym_9065 ^ 2 * ε * (h_step_42186 * N) * s) * aux_sym_10448 p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s) := by ring
    have h_step_45884 : 0 ≤ β * T := mul_nonneg hβ aux_sym_4786.le
    have aux_sym_3199 : (30 * δ + 80 * aux_sym_9065 ^ 2 * u * a + 310 * aux_sym_9065 * δ + 10 * aux_sym_9065 * E₀) * (m * (a * s)) ≤
        N * h_step_42186 * (β / T ^ 3) := by
      calc (30 * δ + 80 * aux_sym_9065 ^ 2 * u * a + 310 * aux_sym_9065 * δ + 10 * aux_sym_9065 * E₀) * (m * (a * s))
          ≤ ((340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right h_step_20630 hmas
        _ = (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * (h_step_42186 * N) * (m * s) := by
            rw [← aux_sym_2090]; ring
        _ ≤ (340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * (h_step_42186 * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_3668 h_step_53037 hs0 h_step_45884) (mul_nonneg h_step_54353 h_step_38307)
        _ = (h_step_42186 * N * β) * ((340 * aux_sym_9065 * δ + 80 * aux_sym_9065 ^ 2 * u + 10 * aux_sym_9065 * F) * T ^ 2) := by ring
        _ ≤ (h_step_42186 * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left h_step_9509 (mul_nonneg h_step_38307 hβ)
        _ = N * h_step_42186 * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * aux_sym_9065 ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * aux_sym_9065 ^ 2 * u * a + 310 * aux_sym_9065 * δ + 10 * aux_sym_9065 * E₀) * (m * (a * s)) := by ring
      _ ≤ N * h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s) + N * h_step_42186 * (β / T ^ 3) := add_le_add aux_sym_918 aux_sym_3199
      _ = N * (h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s + β / T ^ 3)) := by ring
  have aux_sym_9176 : 0 ≤ 30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg h_step_35407 (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) h_step_35407) h2
    linarith
  calc 30 * δ * aux_sym_8248 + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ) * aux_sym_8248
      = (30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ)) * aux_sym_8248 := by ring
    _ ≤ (30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (aux_sym_10448 p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left h_step_50472 aux_sym_9176
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * aux_sym_9065 * (2 * (4 * aux_sym_9065 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (aux_sym_10448 p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact h_step_12338 p hp _ (le_min (aux_sym_4595 p hp) (mul_nonneg hβ aux_sym_4786.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (h_step_42186 * (80 * aux_sym_9065 ^ 2 * ε * aux_sym_10448 p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end aux_sym_9833.Field.AuxNs305.SqrtFinsetNs2
