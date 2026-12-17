import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.V.PolyAlgHomNs5

open Polynomial aux_sym_8266

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797]

local notation "φ" => algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797)

theorem of_poly_lem_40 (p q : aux_sym_1797[X]) (hq : q ≠ 0) :
    polyAlgHomDef (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc aux_sym_1797 := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective aux_sym_1797)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective aux_sym_1797)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective aux_sym_1797
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold polyAlgHomDef
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem aux_ne_zero_lem_13 (l : aux_sym_1797) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : aux_sym_1797)

end

end aux_sym_8266.V.PolyAlgHomNs5

namespace aux_sym_8266.V

open Polynomial aux_sym_8266 aux_sym_8266.V.PolyAlgHomNs5

theorem aux_lem_9712 : polyAlgHomDef_12 := by
  intro aux_sym_1797 _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : aux_sym_1797[X], d ≠ 0 ∧
      ξ = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) n / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective aux_sym_1797
  have hd' : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (aux_ne_zero_lem_13 l)
  have hq : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) n / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) d /
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) =
      algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) n / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (d * f l) := by
    rw [map_mul, div_div]
  unfold polyDef_4 M
  rw [hq, of_poly_lem_40 _ _ hd, of_poly_lem_40 _ _ (mul_ne_zero hd (aux_ne_zero_lem_13 l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end aux_sym_8266.V

namespace aux_sym_8266.V.PolyAlgHomNs5

open Polynomial aux_sym_8266

noncomputable section

variable {aux_sym_1797 : Type} [Field aux_sym_1797]

theorem aux_lem_12809 (l : aux_sym_1797) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h_step_17229.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr aux_sym_2961.symm).isUnit

theorem eq_of_poly_lem_69 [CharZero aux_sym_1797] (l : aux_sym_1797) (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1) (A B γ : aux_sym_1797[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra aux_sym_8036
  have h_step_53770 : ¬ IsUnit B := fun h => aux_sym_8036 (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, h_step_40234⟩ := WfDvdMonoid.exists_irreducible_factor h_step_53770 hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨aux_sym_10729, h_step_54538, h_step_54082⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at h_step_54538
    exact h_step_54082 (h_step_54538 ▸ h_step_40234)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at h_step_54538
  have h_step_33835 : derivative B =
      C ((j : aux_sym_1797) + 1) * q ^ j * derivative q * aux_sym_10729 + q ^ (j + 1) * derivative aux_sym_10729 := by
    rw [h_step_54538, derivative_mul, derivative_pow_succ]
  have h_step_12684 : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have aux_sym_4 : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h h_step_40234)
  have aux_sym_887 : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have aux_sym_10119 : ∀ c : aux_sym_1797, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have aux_sym_8671 := I
  rw [h_step_33835, h_step_54538] at aux_sym_8671
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : aux_sym_1797) + 1) * derivative q * aux_sym_10729) =
        q ^ j * (q * (derivative (f l) * A * aux_sym_10729 + 2 * f l * derivative A * aux_sym_10729 -
          γ * q ^ (j + 1) * aux_sym_10729 ^ 2 - 2 * f l * A * derivative aux_sym_10729)) := by
      linear_combination (-1 : aux_sym_1797[X]) * aux_sym_8671
    have h := mul_left_cancel₀ h_step_12684 key
    have hd : q ∣ 2 * f l * A * C ((j : aux_sym_1797) + 1) * derivative q * aux_sym_10729 := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (aux_sym_10119 2 two_ne_zero (by rw [show (C 2 : aux_sym_1797[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 aux_sym_4
        · exact absurd h3 (aux_sym_10119 _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 aux_sym_887
    · exact absurd h1 h_step_54082
  obtain ⟨f1, hf1⟩ := s1
  have aux_sym_4281 : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (aux_lem_12809 l h_step_17229 aux_sym_2961 q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at aux_sym_8671
  have aux_sym_4295 : q ^ (j + 1) * (A * aux_sym_10729 * f1 * derivative q * (2 * C ((j : aux_sym_1797) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * aux_sym_10729 + 2 * f1 * derivative A * aux_sym_10729 -
        2 * f1 * A * derivative aux_sym_10729 - γ * q ^ j * aux_sym_10729 ^ 2)) := by
    linear_combination (-1 : aux_sym_1797[X]) * aux_sym_8671
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) aux_sym_4295
  have hd : q ∣ A * aux_sym_10729 * f1 * derivative q * (2 * C ((j : aux_sym_1797) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : aux_sym_1797) + 1) - 1 : aux_sym_1797[X]) = C (((2 * j + 1 : ℕ) : aux_sym_1797)) := by
    have e1 : (((2 * j + 1 : ℕ) : aux_sym_1797)) = 2 * ((j : aux_sym_1797) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact aux_sym_4 h4
        · exact h_step_54082 h4
      · exact aux_sym_4281 h3
    · exact aux_sym_887 h2
  · exact aux_sym_10119 _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem eq_zero_of_poly_lem [CharZero aux_sym_1797] (l : aux_sym_1797) (A : aux_sym_1797[X]) (α β : aux_sym_1797)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have aux_sym_7014 : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have aux_sym_619 : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have aux_sym_2634 : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have aux_sym_6603 : (X : aux_sym_1797[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603] at e
  have aux_sym_8036 : ((2 * m + 3 : ℕ) : aux_sym_1797) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply aux_sym_8036
  have : A.coeff m * ((2 * m + 3 : ℕ) : aux_sym_1797) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end aux_sym_8266.V.PolyAlgHomNs5

namespace aux_sym_8266.V

open Polynomial aux_sym_8266 aux_sym_8266.V.PolyAlgHomNs5

theorem aux_lem_29921 : algHomDef_187 := by
  intro aux_sym_1797 _ _ l h_step_17229 aux_sym_2961 z α β hz
  obtain ⟨A, B, aux_sym_6184, hcop, rfl⟩ : ∃ A B : aux_sym_1797[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) A / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective aux_sym_1797
  have hB0 := aux_sym_6184.ne_zero
  have hB' : algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [of_poly_lem_40 _ _ hB0] at hz
    calc _ = algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B ^ 2 *
          (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative (f l)) *
            (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) A / algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B) +
          2 * algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (f l) *
            (algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) (derivative A * B - A * derivative B) /
              algebraMap aux_sym_1797[X] (RatFunc aux_sym_1797) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := eq_of_poly_lem_69 l h_step_17229 aux_sym_2961 A B _ aux_sym_6184 hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := eq_zero_of_poly_lem l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end aux_sym_8266.V
