import Mathlib
import Proofs.AbelianHeights.VAbs186

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.V.LinearRecurrenceNs170

open Polynomial AbelianHeightsNs446

noncomputable section

variable {towerBound : Type} [Field towerBound]

local notation "φ" => algebraMap towerBound[X] (RatFunc towerBound)

theorem deriv_eq_lem_98 (p q : towerBound[X]) (hq : q ≠ 0) :
    derivDef_24 (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc towerBound := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective towerBound)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective towerBound)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective towerBound
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold derivDef_24
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem poly_ne_zero_lem (l : towerBound) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : towerBound)

end

end AbelianHeightsNs446.V.LinearRecurrenceNs170

namespace AbelianHeightsNs446.V

open Polynomial AbelianHeightsNs446 AbelianHeightsNs446.V.LinearRecurrenceNs170

theorem linear_recurrence_exists_lem_34 : IsAbelianHeightsEqPred732 := by
  intro towerBound _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : towerBound[X], d ≠ 0 ∧
      ξ = algebraMap towerBound[X] (RatFunc towerBound) n / algebraMap towerBound[X] (RatFunc towerBound) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective towerBound
  have hd' : algebraMap towerBound[X] (RatFunc towerBound) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap towerBound[X] (RatFunc towerBound) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (poly_ne_zero_lem l)
  have hq : algebraMap towerBound[X] (RatFunc towerBound) n / algebraMap towerBound[X] (RatFunc towerBound) d /
      algebraMap towerBound[X] (RatFunc towerBound) (f l) =
      algebraMap towerBound[X] (RatFunc towerBound) n / algebraMap towerBound[X] (RatFunc towerBound) (d * f l) := by
    rw [map_mul, div_div]
  unfold derivDef_14 M
  rw [hq, deriv_eq_lem_98 _ _ hd, deriv_eq_lem_98 _ _ (mul_ne_zero hd (poly_ne_zero_lem l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end AbelianHeightsNs446.V

namespace AbelianHeightsNs446.V.LinearRecurrenceNs170

open Polynomial AbelianHeightsNs446

noncomputable section

variable {towerBound : Type} [Field towerBound]

theorem abelian_heights_eq_lem_1252 (l : towerBound) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h_ne_zero_hyp_608.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr val_fld_1682.symm).isUnit

theorem linear_recurrence_eq_of_deriv_coprime_lem [CharZero towerBound] (l : towerBound) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (A B γ : towerBound[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have h_ne_zero_hyp_2002 : ¬ IsUnit B := fun h => coeff_ne_zero_of_val_lem (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, h_step_hyp_45578⟩ := WfDvdMonoid.exists_irreducible_factor h_ne_zero_hyp_2002 hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨WittSubspaceNs1172, h_eq_hyp_9552, h_le_hyp_14900⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at h_eq_hyp_9552
    exact h_le_hyp_14900 (h_eq_hyp_9552 ▸ h_step_hyp_45578)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at h_eq_hyp_9552
  have h_step_hyp_38314 : derivative B =
      C ((j : towerBound) + 1) * q ^ j * derivative q * WittSubspaceNs1172 + q ^ (j + 1) * derivative WittSubspaceNs1172 := by
    rw [h_eq_hyp_9552, derivative_mul, derivative_pow_succ]
  have h_ne_zero_hyp_424 : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have norm_le_lem : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h h_step_hyp_45578)
  have matrix_lt_lem_16 : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have matrix_linear_le_lem_2276 : ∀ c : towerBound, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have IsCoreArithmeticLePred400 := I
  rw [h_step_hyp_38314, h_eq_hyp_9552] at IsCoreArithmeticLePred400
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : towerBound) + 1) * derivative q * WittSubspaceNs1172) =
        q ^ j * (q * (derivative (f l) * A * WittSubspaceNs1172 + 2 * f l * derivative A * WittSubspaceNs1172 -
          γ * q ^ (j + 1) * WittSubspaceNs1172 ^ 2 - 2 * f l * A * derivative WittSubspaceNs1172)) := by
      linear_combination (-1 : towerBound[X]) * IsCoreArithmeticLePred400
    have h := mul_left_cancel₀ h_ne_zero_hyp_424 key
    have hd : q ∣ 2 * f l * A * C ((j : towerBound) + 1) * derivative q * WittSubspaceNs1172 := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (matrix_linear_le_lem_2276 2 two_ne_zero (by rw [show (C 2 : towerBound[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 norm_le_lem
        · exact absurd h3 (matrix_linear_le_lem_2276 _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 matrix_lt_lem_16
    · exact absurd h1 h_le_hyp_14900
  obtain ⟨f1, hf1⟩ := s1
  have matrix_linear_exists_lem_574 : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (abelian_heights_eq_lem_1252 l h_ne_zero_hyp_608 val_fld_1682 q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at IsCoreArithmeticLePred400
  have core_arithmetic_eq_of_matrix_lem_356 : q ^ (j + 1) * (A * WittSubspaceNs1172 * f1 * derivative q * (2 * C ((j : towerBound) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * WittSubspaceNs1172 + 2 * f1 * derivative A * WittSubspaceNs1172 -
        2 * f1 * A * derivative WittSubspaceNs1172 - γ * q ^ j * WittSubspaceNs1172 ^ 2)) := by
    linear_combination (-1 : towerBound[X]) * IsCoreArithmeticLePred400
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) core_arithmetic_eq_of_matrix_lem_356
  have hd : q ∣ A * WittSubspaceNs1172 * f1 * derivative q * (2 * C ((j : towerBound) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : towerBound) + 1) - 1 : towerBound[X]) = C (((2 * j + 1 : ℕ) : towerBound)) := by
    have e1 : (((2 * j + 1 : ℕ) : towerBound)) = 2 * ((j : towerBound) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact norm_le_lem h4
        · exact h_le_hyp_14900 h4
      · exact matrix_linear_exists_lem_574 h3
    · exact matrix_lt_lem_16 h2
  · exact matrix_linear_le_lem_2276 _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem linear_recurrence_eq_zero_of_deriv_lem [CharZero towerBound] (l : towerBound) (A : towerBound[X]) (α β : towerBound)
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
  have matrix_linear_mem_lem_1776 : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have matrix_linear_ne_zero_lem_38 : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have matrix_linear_mem_lem_616 : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have polynomialRingsDef_754 : (X : towerBound[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754] at e
  have coeff_ne_zero_of_val_lem : ((2 * m + 3 : ℕ) : towerBound) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply coeff_ne_zero_of_val_lem
  have : A.coeff m * ((2 * m + 3 : ℕ) : towerBound) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end AbelianHeightsNs446.V.LinearRecurrenceNs170

namespace AbelianHeightsNs446.V

open Polynomial AbelianHeightsNs446 AbelianHeightsNs446.V.LinearRecurrenceNs170

theorem coprime_exists_lem_28 : IsAbelianHeightsNeZeroPred64 := by
  intro towerBound _ _ l h_ne_zero_hyp_608 val_fld_1682 z α β hz
  obtain ⟨A, B, val_fld_3706, hcop, rfl⟩ : ∃ A B : towerBound[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap towerBound[X] (RatFunc towerBound) A / algebraMap towerBound[X] (RatFunc towerBound) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective towerBound
  have hB0 := val_fld_3706.ne_zero
  have hB' : algebraMap towerBound[X] (RatFunc towerBound) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [deriv_eq_lem_98 _ _ hB0] at hz
    calc _ = algebraMap towerBound[X] (RatFunc towerBound) B ^ 2 *
          (algebraMap towerBound[X] (RatFunc towerBound) (derivative (f l)) *
            (algebraMap towerBound[X] (RatFunc towerBound) A / algebraMap towerBound[X] (RatFunc towerBound) B) +
          2 * algebraMap towerBound[X] (RatFunc towerBound) (f l) *
            (algebraMap towerBound[X] (RatFunc towerBound) (derivative A * B - A * derivative B) /
              algebraMap towerBound[X] (RatFunc towerBound) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := linear_recurrence_eq_of_deriv_coprime_lem l h_ne_zero_hyp_608 val_fld_1682 A B _ val_fld_3706 hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := linear_recurrence_eq_zero_of_deriv_lem l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end AbelianHeightsNs446.V
