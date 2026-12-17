import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.Weierstrass.WeierstrassPolyRingHomInjective
import Proofs.Polynomial.PolyAlgHomPrimeEq
import Proofs.Derivation.DerivationPolyLocalizationEq
import Proofs.Derivation.DerivationNormEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.AuxNs6003

open Polynomial

noncomputable section

theorem aux_lem_29833 (h2b : aux_sym_8266.V.polyAlgHomAevalDef_6) (h5 : aux_sym_8266.V.aux_sym_3077) : aux_sym_8266.V.derivationMvpolyAevalDef_8 := by
  intro aux_sym_1797 _ _ _ l h_step_17229 aux_sym_2961 C _ δ hδ
  have h_step_33329 : l - 1 ≠ 0 := sub_ne_zero.mpr aux_sym_2961
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (aux_sym_8266.aux_sym_61 l C : aux_sym_1797) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have aux_sym_8433 : aux_sym_8266.Q l C ^ 3 - aux_sym_8266.R l C ^ 2 ≠ 0 := by
    have h := h5 aux_sym_1797 l h_step_17229 aux_sym_2961 C
    simpa [aux_sym_8266.AuxNs261, aux_sym_8266.auxDef_14107, aux_sym_8266.auxDef_12785, aux_sym_8266.aux_sym_2737] using h
  have aux_sym_6679 : aux_sym_8266.R l C ^ 2 - aux_sym_8266.Q l C ^ 3 ≠ 0 := by
    intro h; apply aux_sym_8433; linear_combination -h
  have h_step_15744 : 2 * aux_sym_8266.a l * l * (l - 1) = 1 := by
    rw [aux_sym_8266.a]; field_simp
  set aux_sym_5336 : aux_sym_1797 := (2 * aux_sym_8266.R l C * δ (aux_sym_8266.R l C) - 3 * aux_sym_8266.Q l C ^ 2 * δ (aux_sym_8266.Q l C)) /
    (6 * (aux_sym_8266.R l C ^ 2 - aux_sym_8266.Q l C ^ 3)) with h_step_9466
  set aux_sym_5555 : aux_sym_1797 := (2 * aux_sym_8266.Q l C * δ (aux_sym_8266.R l C) - 3 * aux_sym_8266.R l C * δ (aux_sym_8266.Q l C)) /
    (6 * (aux_sym_8266.R l C ^ 2 - aux_sym_8266.Q l C ^ 3)) with h_step_13951
  have h_step_39428 : δ (aux_sym_8266.Q l C) = 2 * aux_sym_8266.Q l C * aux_sym_5336 - 2 * aux_sym_8266.R l C * aux_sym_5555 := by
    rw [h_step_9466, h_step_13951]; field_simp; ring
  have h_step_53081 : δ (aux_sym_8266.R l C) = 3 * aux_sym_8266.R l C * aux_sym_5336 - 3 * aux_sym_8266.Q l C ^ 2 * aux_sym_5555 := by
    rw [h_step_9466, h_step_13951]; field_simp; ring
  set ι := algebraMap aux_sym_1797 (RatFunc aux_sym_1797) with hι
  have h_step_18950 : Function.Injective ι := (algebraMap aux_sym_1797 (RatFunc aux_sym_1797)).injective
  set x : RatFunc aux_sym_1797 := RatFunc.X with h_step_5469
  set F := algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (aux_sym_8266.f l) with h_step_29193
  set aux_sym_5369 := algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (aux_sym_8266.f l)) with h_step_56068
  set X := aux_sym_8266.V.aux_sym_1849 l C with h_step_47152
  set aux_sym_2064 := aux_sym_8266.aux_sym_2064 l C with h_step_16129
  set aux_sym_10014 : RatFunc aux_sym_1797 := ((aux_sym_8266.aux_sym_61 l C : ℕ) : RatFunc aux_sym_1797) with h_step_6077
  have h_step_25673 : aux_sym_3501 x = 1 := aux_eq_lem_7376
  have h_step_36716 : aux_decl_190 δ x = 0 := eq_zero_of_derivation_lem_72 δ
  have hdc : ∀ c : aux_sym_1797, aux_sym_3501 (ι c) = 0 := alg_hom_eq_zero_lem_5
  have aux_sym_7728 : ∀ c : aux_sym_1797, aux_decl_190 δ (ι c) = ι (δ c) := alg_hom_eq_of_derivation_lem_24 δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [h_step_29193, aux_sym_8266.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, aux_sym_6773]
  have aux_sym_2568 : aux_sym_5369 = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [h_step_56068, ← poly_alg_hom_eq_lem_34, ← h_step_29193, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, h_step_25673, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [aux_sym_8266.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : aux_sym_1797)
  have hM : ∀ z, aux_sym_8266.M l z = aux_sym_5369 * z + 2 * F * aux_sym_3501 z := by
    intro z; rw [aux_sym_8266.M, aux_sym_730]
  have hV1 : X = x + ι (aux_sym_8266.p l C) - (aux_sym_5369 * aux_sym_2064 + 2 * F * aux_sym_3501 aux_sym_2064) := by
    rw [← hM]; exact aux_sym_8266.V.aux_lem_27196 aux_sym_1797 l C
  have hV2 : F * aux_sym_3501 X ^ 2 = aux_sym_10014 * (X ^ 3 - 3 * ι (aux_sym_8266.Q l C) * X + 2 * ι (aux_sym_8266.R l C)) := by
    have h := h2b aux_sym_1797 l h_step_17229 aux_sym_2961 C
    rw [aux_sym_8266.poly_eq_lem_196 l C hn, aux_sym_730] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have h_step_13461 : aux_sym_10014 = ι (aux_sym_8266.aux_sym_61 l C : aux_sym_1797) := by rw [h_step_6077, map_natCast]
  have h_step_3696 : aux_sym_10014 ≠ 0 := by
    rw [h_step_13461]; exact (map_ne_zero ι).mpr hn
  have hdn : aux_sym_3501 aux_sym_10014 = 0 := by rw [h_step_13461]; exact hdc _
  have aux_sym_9403 : aux_decl_190 δ aux_sym_10014 = 0 := by rw [h_step_13461, aux_sym_7728, Derivation.map_natCast, map_zero]
  have h_step_16731 : aux_decl_190 δ (ι l) = 1 := by rw [aux_sym_7728, hδ, map_one]
  have ha : 2 * ι (aux_sym_8266.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι h_step_15744
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : aux_sym_3501 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := alg_hom_eq_lem_292 X h0
    have h_step_7713 : aux_sym_8266.M l aux_sym_2064 = ι (aux_sym_8266.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (aux_sym_8266.V.aux_lem_29921 aux_sym_1797 l h_step_17229 aux_sym_2961 aux_sym_2064 _ _ h_step_7713).2.2
    exact one_ne_zero this
  have heq' : aux_decl_190 δ (ι (aux_sym_8266.Q l C)) = 2 * ι (aux_sym_8266.Q l C) * ι aux_sym_5336 - 2 * ι (aux_sym_8266.R l C) * ι aux_sym_5555 := by
    rw [aux_sym_7728, h_step_39428]; simp only [map_sub, map_mul, map_ofNat]
  have h_step_42248 : aux_decl_190 δ (ι (aux_sym_8266.R l C)) = 3 * ι (aux_sym_8266.R l C) * ι aux_sym_5336 - 3 * ι (aux_sym_8266.Q l C) ^ 2 * ι aux_sym_5555 := by
    rw [aux_sym_7728, h_step_53081]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := aux_sym_6716 aux_sym_3501 (aux_decl_190 δ) x (ι l) (ι (aux_sym_8266.p l C)) (ι (aux_sym_8266.Q l C)) (ι (aux_sym_8266.R l C)) aux_sym_10014
    (ι (aux_sym_8266.a l)) (ι aux_sym_5336) (ι aux_sym_5555) aux_sym_2064 X F aux_sym_5369 aux_eq_lem_7376 (eq_zero_of_derivation_lem_72 δ) (hdc _) h_step_16731 (hdc _)
    heq' (hdc _) h_step_42248 hdn aux_sym_9403 (hdc _) (hdc _) (hdc _)
    (aux_lem_290 δ) hF aux_sym_2568 hV1 hV2 hX1 hF0 ha
  obtain ⟨z, h_step_4499⟩ : ∃ z, z = (aux_decl_190 δ X - (ι aux_sym_5555 * X ^ 2 + ι aux_sym_5336 * X - 2 * ι (aux_sym_8266.Q l C) * ι aux_sym_5555) +
      2 * ι (aux_sym_8266.a l) * x * (x - 1) * aux_sym_3501 X - ι aux_sym_5555 * F * aux_sym_2064 * aux_sym_3501 X) / (aux_sym_3501 X * F) := ⟨_, rfl⟩
  rw [← h_step_4499] at hs1
  have h_step_12873 : aux_sym_8266.M l z = ι (aux_sym_5336 - aux_sym_5555 * aux_sym_8266.p l C - 2 * aux_sym_8266.a l * l) + ι (2 * aux_sym_8266.a l - aux_sym_5555) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨h_step_18726, hα, hβ⟩ := aux_sym_8266.V.aux_lem_29921 aux_sym_1797 l h_step_17229 aux_sym_2961 z _ _ h_step_12873
  have aux_sym_969 : aux_sym_5555 = 2 * aux_sym_8266.a l := by linear_combination -hβ
  have aux_sym_6640 : aux_sym_5336 = 2 * aux_sym_8266.a l * (aux_sym_8266.p l C + l) := by linear_combination hα + aux_sym_8266.p l C * aux_sym_969
  have hη : aux_decl_190 δ X = (2 * ι (aux_sym_8266.a l) * X ^ 2 + 2 * ι (aux_sym_8266.a l) * (ι (aux_sym_8266.p l C) + ι l) * X -
      2 * ι (aux_sym_8266.Q l C) * (2 * ι (aux_sym_8266.a l))) - 2 * ι (aux_sym_8266.a l) * x * (x - 1) * aux_sym_3501 X +
      2 * ι (aux_sym_8266.a l) * F * aux_sym_2064 * aux_sym_3501 X := by
    have h_step_22335 : ι aux_sym_5555 = 2 * ι (aux_sym_8266.a l) := by rw [aux_sym_969, map_mul, map_ofNat]
    have h_step_12079 : ι aux_sym_5336 = 2 * ι (aux_sym_8266.a l) * (ι (aux_sym_8266.p l C) + ι l) := by
      rw [aux_sym_6640, map_mul, map_mul, map_add, map_ofNat]
    rw [h_step_18726, eq_comm, div_eq_zero_iff] at h_step_4499
    rcases h_step_4499 with h | h
    · rw [h_step_12079, h_step_22335] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have aux_sym_8470 := aux_lem_23477 aux_sym_3501 (ι (aux_sym_8266.Q l C)) (ι (aux_sym_8266.R l C)) aux_sym_10014 X F aux_sym_5369
    (by rw [h_step_29193, h_step_56068, poly_alg_hom_eq_lem_34]) (hdc _) (hdc _) hdn hV2 hX1
  have aux_sym_4074 := aux_sym_7381 aux_sym_3501 (aux_decl_190 δ) x (ι l) (ι (aux_sym_8266.p l C)) (ι (aux_sym_8266.Q l C)) aux_sym_10014 (ι (aux_sym_8266.a l)) aux_sym_2064 X F aux_sym_5369
    aux_eq_lem_7376 (eq_zero_of_derivation_lem_72 δ) (hdc _) h_step_16731 hdn (hdc _) (hdc _) (aux_lem_290 δ) hF aux_sym_2568 hV1 aux_sym_8470 hη h_step_3696 ha
  have h_step_49038 := aux_sym_4074
  rw [← hM, aux_sym_7728] at h_step_49038
  have h_step_51547 : aux_sym_8266.M l (aux_decl_190 δ aux_sym_2064 + ι (aux_sym_8266.a l) * (aux_sym_3501 X / aux_sym_10014 + (X + 3 * x - 2 - ι (aux_sym_8266.p l C)) * aux_sym_2064 +
      2 * x * (x - 1) * aux_sym_3501 aux_sym_2064 - 1)) =
      ι (δ (aux_sym_8266.p l C) - aux_sym_8266.a l * (aux_sym_8266.p l C ^ 2 + 2 * l * aux_sym_8266.p l C + l - aux_sym_8266.Q l C)) + ι 0 * x := by
    rw [h_step_49038]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (aux_sym_8266.V.aux_lem_29921 aux_sym_1797 l h_step_17229 aux_sym_2961 _ _ _ h_step_51547).2.1
  have h_step_39298 : δ (aux_sym_8266.p l C) = aux_sym_8266.a l * (aux_sym_8266.p l C ^ 2 + 2 * l * aux_sym_8266.p l C + l - aux_sym_8266.Q l C) := by
    linear_combination hp
  have h_step_48822 : δ (aux_sym_8266.a l) = -(2 * aux_sym_8266.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ h_step_15744
    have hδ2 : δ (2 : aux_sym_1797) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (aux_sym_8266.a l) * h - δ (aux_sym_8266.a l) * h_step_15744
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (aux_sym_8266.aux_sym_2737 l C) (aux_sym_8266.D ℤ (aux_sym_8266.aux_sym_6285 ℤ))
    rw [aux_sym_8266.aux_eq_lem_6763, map_one, hδ]
  · show δ (aux_sym_8266.a l) = MvPolynomial.aeval (aux_sym_8266.aux_sym_2737 l C) (aux_sym_8266.D ℤ (aux_sym_8266.aux_sym_2453 ℤ))
    rw [aux_sym_8266.aux_eq_lem_12326]
    simp [aux_sym_8266.aux_sym_2453, aux_sym_8266.aux_sym_6285, aux_sym_8266.aux_sym_2737, h_step_48822]
  · show δ (aux_sym_8266.P l C) = MvPolynomial.aeval (aux_sym_8266.aux_sym_2737 l C) (aux_sym_8266.D ℤ (aux_sym_8266.aux_sym_7821 ℤ))
    rw [aux_sym_8266.aux_eq_lem_10204]
    simp [aux_sym_8266.aux_sym_2453, aux_sym_8266.aux_sym_6285, aux_sym_8266.aux_sym_7821, aux_sym_8266.auxDef_14107, aux_sym_8266.aux_sym_2906, aux_sym_8266.aux_sym_2737, aux_sym_8266.P, h_step_39298, hδ]
    linear_combination -h_step_15744
  · show δ (aux_sym_8266.Q l C) = MvPolynomial.aeval (aux_sym_8266.aux_sym_2737 l C) (aux_sym_8266.D ℤ (aux_sym_8266.auxDef_14107 ℤ))
    rw [aux_sym_8266.aux_eq_lem_8468]
    simp [aux_sym_8266.aux_sym_2453, aux_sym_8266.aux_sym_7821, aux_sym_8266.auxDef_14107, aux_sym_8266.auxDef_12785, aux_sym_8266.aux_sym_2737, aux_sym_8266.P, h_step_39428, aux_sym_6640, aux_sym_969]
    ring
  · show δ (aux_sym_8266.R l C) = MvPolynomial.aeval (aux_sym_8266.aux_sym_2737 l C) (aux_sym_8266.D ℤ (aux_sym_8266.auxDef_12785 ℤ))
    rw [aux_sym_8266.aux_eq_lem_15099]
    simp [aux_sym_8266.aux_sym_2453, aux_sym_8266.aux_sym_7821, aux_sym_8266.auxDef_14107, aux_sym_8266.auxDef_12785, aux_sym_8266.aux_sym_2737, aux_sym_8266.P, h_step_53081, aux_sym_6640, aux_sym_969]
    ring

end

end aux_sym_8266.V.AuxNs6003
