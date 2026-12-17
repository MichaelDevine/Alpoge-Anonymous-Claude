import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.AuxNs6003

variable {aux_sym_1797 : Type} [Field aux_sym_1797] (d e : Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797))

theorem eq_zero_of_derivation_lem_38 (D : Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797)) : D (2 : RatFunc aux_sym_1797) = 0 := by
  have h := D.map_natCast 2
  rwa [Nat.cast_ofNat] at h

theorem eq_zero_of_derivation_lem_54 (D : Derivation ℤ (RatFunc aux_sym_1797) (RatFunc aux_sym_1797)) : D (3 : RatFunc aux_sym_1797) = 0 := by
  have h := D.map_natCast 3
  rwa [Nat.cast_ofNat] at h

theorem aux_lem_23477 (aux_sym_7115 aux_sym_2058 aux_sym_10014 X F aux_sym_5369 : RatFunc aux_sym_1797) (h_step_23571 : d F = aux_sym_5369) (h_step_49406 : d aux_sym_7115 = 0) (hdr : d aux_sym_2058 = 0)
    (hdn : d aux_sym_10014 = 0) (hV2 : F * d X ^ 2 = aux_sym_10014 * (X ^ 3 - 3 * aux_sym_7115 * X + 2 * aux_sym_2058)) (hX1 : d X ≠ 0) :
    aux_sym_5369 * d X + 2 * F * d (d X) = 3 * aux_sym_10014 * (X ^ 2 - aux_sym_7115) := by
  have h := congrArg d hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, eq_zero_of_derivation_lem_38, eq_zero_of_derivation_lem_54, smul_eq_mul,
    nsmul_eq_mul, h_step_23571, h_step_49406, hdr, hdn] at h
  apply mul_left_cancel₀ hX1
  linear_combination h

theorem aux_sym_6716 (x aux_sym_2211 aux_sym_4184 aux_sym_7115 aux_sym_2058 aux_sym_10014 aux_sym_9766 aux_sym_5336 aux_sym_5555 aux_sym_2064 X F aux_sym_5369 : RatFunc aux_sym_1797)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d aux_sym_2211 = 0) (h_step_16731 : e aux_sym_2211 = 1)
    (h_step_49406 : d aux_sym_7115 = 0) (heq : e aux_sym_7115 = 2 * aux_sym_7115 * aux_sym_5336 - 2 * aux_sym_2058 * aux_sym_5555)
    (hdr : d aux_sym_2058 = 0) (aux_sym_3326 : e aux_sym_2058 = 3 * aux_sym_2058 * aux_sym_5336 - 3 * aux_sym_7115 ^ 2 * aux_sym_5555)
    (hdn : d aux_sym_10014 = 0) (aux_sym_9403 : e aux_sym_10014 = 0) (hda : d aux_sym_9766 = 0) (h_step_37981 : d aux_sym_5336 = 0) (h_step_28033 : d aux_sym_5555 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - aux_sym_2211)) (aux_sym_2568 : aux_sym_5369 = 3 * x ^ 2 - 2 * (1 + aux_sym_2211) * x + aux_sym_2211)
    (hV1 : X = x + aux_sym_4184 - (aux_sym_5369 * aux_sym_2064 + 2 * F * d aux_sym_2064))
    (hV2 : F * d X ^ 2 = aux_sym_10014 * (X ^ 3 - 3 * aux_sym_7115 * X + 2 * aux_sym_2058))
    (hX1 : d X ≠ 0) (hF0 : F ≠ 0) (ha : 2 * aux_sym_9766 * aux_sym_2211 * (aux_sym_2211 - 1) = 1) :
    aux_sym_5369 * ((e X - (aux_sym_5555 * X ^ 2 + aux_sym_5336 * X - 2 * aux_sym_7115 * aux_sym_5555) + 2 * aux_sym_9766 * x * (x - 1) * d X -
               aux_sym_5555 * F * aux_sym_2064 * d X) / (d X * F)) +
      2 * F * d ((e X - (aux_sym_5555 * X ^ 2 + aux_sym_5336 * X - 2 * aux_sym_7115 * aux_sym_5555) + 2 * aux_sym_9766 * x * (x - 1) * d X -
          aux_sym_5555 * F * aux_sym_2064 * d X) / (d X * F)) =
      (aux_sym_5336 - aux_sym_5555 * aux_sym_4184 - 2 * aux_sym_9766 * aux_sym_2211) + (2 * aux_sym_9766 - aux_sym_5555) * x := by
  have h_step_23571 : d F = aux_sym_5369 := by
    rw [hF, aux_sym_2568]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_step_16731]
    ring
  have aux_sym_8470 := aux_lem_23477 d aux_sym_7115 aux_sym_2058 aux_sym_10014 X F aux_sym_5369 h_step_23571 h_step_49406 hdr hdn hV2 hX1
  have aux_sym_5187 := congrArg e hV2
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, eq_zero_of_derivation_lem_38, eq_zero_of_derivation_lem_54, smul_eq_mul,
    nsmul_eq_mul, heF, heq, aux_sym_3326, aux_sym_9403, ← hcomm X] at aux_sym_5187
  obtain ⟨z, h_step_4499⟩ : ∃ z, z = (e X - (aux_sym_5555 * X ^ 2 + aux_sym_5336 * X - 2 * aux_sym_7115 * aux_sym_5555) + 2 * aux_sym_9766 * x * (x - 1) * d X -
      aux_sym_5555 * F * aux_sym_2064 * d X) / (d X * F) := ⟨_, rfl⟩
  rw [← h_step_4499]
  have hz : z * (d X * F) = e X - (aux_sym_5555 * X ^ 2 + aux_sym_5336 * X - 2 * aux_sym_7115 * aux_sym_5555) + 2 * aux_sym_9766 * x * (x - 1) * d X -
      aux_sym_5555 * F * aux_sym_2064 * d X := by
    rw [h_step_4499]; exact div_mul_cancel₀ _ (mul_ne_zero hX1 hF0)
  have h_step_24935 := congrArg d hz
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, eq_zero_of_derivation_lem_38, eq_zero_of_derivation_lem_54, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_one_eq_zero, h_step_23571, hdx, h_step_49406, hda, h_step_37981, h_step_28033] at h_step_24935
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hX1) hF0)
  linear_combination (norm := skip) (2 * F * d X) * h_step_24935 +
    (-z * F * d X + 2 * aux_sym_9766 * x * (x - 1) * d X - aux_sym_5555 * F * aux_sym_2064 * d X) * aux_sym_8470 -
    3 * aux_sym_10014 * (X ^ 2 - aux_sym_7115) * hz + aux_sym_5187 - (3 * aux_sym_5555 * X + 3 * aux_sym_5336) * hV2 - aux_sym_5555 * F * d X ^ 2 * hV1 -
    x * (x - 1) * d X ^ 2 * ha
  subst hF aux_sym_2568
  ring1

theorem aux_sym_7381 (x aux_sym_2211 aux_sym_4184 aux_sym_7115 aux_sym_10014 aux_sym_9766 aux_sym_2064 X F aux_sym_5369 : RatFunc aux_sym_1797)
    (hdx : d x = 1) (hex : e x = 0) (hdl : d aux_sym_2211 = 0) (h_step_16731 : e aux_sym_2211 = 1)
    (hdn : d aux_sym_10014 = 0) (aux_sym_4142 : d aux_sym_4184 = 0) (hda : d aux_sym_9766 = 0)
    (hcomm : ∀ z, d (e z) = e (d z))
    (hF : F = x * (x - 1) * (x - aux_sym_2211)) (aux_sym_2568 : aux_sym_5369 = 3 * x ^ 2 - 2 * (1 + aux_sym_2211) * x + aux_sym_2211)
    (hV1 : X = x + aux_sym_4184 - (aux_sym_5369 * aux_sym_2064 + 2 * F * d aux_sym_2064))
    (aux_sym_8470 : aux_sym_5369 * d X + 2 * F * d (d X) = 3 * aux_sym_10014 * (X ^ 2 - aux_sym_7115))
    (hη : e X = (2 * aux_sym_9766 * X ^ 2 + 2 * aux_sym_9766 * (aux_sym_4184 + aux_sym_2211) * X - 2 * aux_sym_7115 * (2 * aux_sym_9766)) -
      2 * aux_sym_9766 * x * (x - 1) * d X + 2 * aux_sym_9766 * F * aux_sym_2064 * d X)
    (hn : aux_sym_10014 ≠ 0) (ha : 2 * aux_sym_9766 * aux_sym_2211 * (aux_sym_2211 - 1) = 1) :
    aux_sym_5369 * (e aux_sym_2064 + aux_sym_9766 * (d X / aux_sym_10014 + (X + 3 * x - 2 - aux_sym_4184) * aux_sym_2064 + 2 * x * (x - 1) * d aux_sym_2064 - 1)) +
      2 * F * d (e aux_sym_2064 + aux_sym_9766 * (d X / aux_sym_10014 + (X + 3 * x - 2 - aux_sym_4184) * aux_sym_2064 + 2 * x * (x - 1) * d aux_sym_2064 - 1)) =
      (e aux_sym_4184 - aux_sym_9766 * (aux_sym_4184 ^ 2 + 2 * aux_sym_2211 * aux_sym_4184 + aux_sym_2211 - aux_sym_7115)) + 0 * x := by
  have h_step_23571 : d F = aux_sym_5369 := by
    rw [hF, aux_sym_2568]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hdl]
    ring
  have heF : e F = -(x * (x - 1)) := by
    rw [hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hex, h_step_16731]
    ring
  have h_step_12679 : d aux_sym_5369 = 6 * x - 2 * (1 + aux_sym_2211) := by
    rw [aux_sym_2568]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, eq_zero_of_derivation_lem_38, eq_zero_of_derivation_lem_54,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hdx, hdl]
    ring
  have h_step_3522 : e aux_sym_5369 = -(2 * x - 1) := by
    rw [aux_sym_2568]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, eq_zero_of_derivation_lem_38, eq_zero_of_derivation_lem_54,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, hex, h_step_16731]
    ring
  have h_step_24501 := congrArg e hV1
  simp only [Derivation.leibniz, map_add, map_sub, eq_zero_of_derivation_lem_38, smul_eq_mul, hex, heF, h_step_3522,
    ← hcomm aux_sym_2064] at h_step_24501
  have h_step_53645 := congrArg d hV1
  simp only [Derivation.leibniz, map_add, map_sub, eq_zero_of_derivation_lem_38, smul_eq_mul, hdx, aux_sym_4142, h_step_23571, h_step_12679] at h_step_53645
  have hinv : aux_sym_10014 * aux_sym_10014⁻¹ = 1 := mul_inv_cancel₀ hn
  have h_step_469 : aux_sym_5369 * (d X * aux_sym_10014⁻¹) + 2 * F * (d (d X) * aux_sym_10014⁻¹) = 3 * (X ^ 2 - aux_sym_7115) := by
    linear_combination aux_sym_10014⁻¹ * aux_sym_8470 + 3 * (X ^ 2 - aux_sym_7115) * hinv
  simp only [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, map_add, map_sub, eq_zero_of_derivation_lem_38,
    eq_zero_of_derivation_lem_54, Derivation.map_one_eq_zero, smul_eq_mul, hdx, hda, aux_sym_4142, hdn, mul_zero,
    zero_mul, add_zero]
  generalize hY : d X = Y at h_step_53645 h_step_469 hη ⊢
  subst h_step_53645
  subst hV1
  subst hF aux_sym_2568
  linear_combination h_step_24501 - hη + aux_sym_9766 * h_step_469 - ((2 * x - 1) * aux_sym_2064 + 2 * x * (x - 1) * d aux_sym_2064) * ha

end aux_sym_8266.V.AuxNs6003
