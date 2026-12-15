import Proofs.WittSubspace.WittSubspaceFieldNsFieldInfPlaceMatrix

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2

theorem core_arithmetic_eq_lem_3570 (N q d t u j : ℕ) :
    absDef_64 N q d t u (j + 1) = 4 * (absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t) + 2 + absDef_366 N q d t u := rfl

theorem core_arithmetic_eq_lem_14198 (N q d t u j : ℕ) :
    absDef_60 N q d t u (j + 2) = absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t + (d - 1) * absDef_64 N q d t u
            (j + 1) := rfl

theorem core_arithmetic_eq_lem_25336 (N q d t u : ℕ) (hd : 1 ≤ d) :
    (absDef_366 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (coreArithmeticDef_2268 N q d t * ((2 * kappa11 N q d t +
      1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) + coreArithmeticDef_2502 N q d t * N)) := by
  have he : 0 < coreArithmeticDef_430 N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have matrix_linear_eq_zero_lem_1192 : (coreArithmeticDef_430 N q d t : ℝ) ≠ 0 := by positivity
  simp only [absDef_366]; push_cast; field_simp; ring

theorem core_arithmetic_eq_lem_10048 (N q d t u j : ℕ) (h' : ℝ) :
    IsAbsLePred74 N q d t u h' (j + 1) = (d : ℝ) * (coreArithmeticDef_2268 N q d t * ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) *
      coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) + coreArithmeticDef_2502 N q d t * N) + (1 + 1 / (4 * d)) * h' * absDef_60 N q d t u
          (j + 2) :=
  rfl

theorem core_arithmetic_le_lem_4254 (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem core_arithmetic_le_lem_338 (N q d t u : ℕ) : (u + 1) * N ≤ polynomialRingsDef_92 N q d t u := by
  unfold polynomialRingsDef_92
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem core_arithmetic_le_lem_2926 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (h_le_hyp_8336 : 0 ≤ γ) (h_step_hyp_4904 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (h_le_hyp_1094 : 1 ≤ N * (u + 1) * h') (h_le_hyp_8098 : 1 / K ≤ h')
    (infPlaceFinPlaceDiscrDef : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have h_ne_zero_hyp_1506 : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have matrix_linear_eq_lem_9940 : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left h_le_hyp_8336 h_le_hyp_1094
  have matrix_linear_eq_lem_662 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have matrix_linear_eq_lem_8308 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have core_arithmetic_eq_lem_18972 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX h_ne_zero_hyp_1506
  rw [e1]
  nlinarith [e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_le_hyp_8098]

theorem core_arithmetic_exists_lem_654 : IsWittSubspaceLePred100 := by
  intro N q d t u h' x J hN hd matrix_eq_zero_lem_168 hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have infPlaceFinPlaceDiscrDef : 0 < h' := by nlinarith
  have h_le_hyp_1094 : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ polynomialRingsDef_92 N q d t u := by exact_mod_cast core_arithmetic_le_lem_338 N q d t u
  have h_eq_hyp_3408 : (0 : ℝ) < polynomialRingsDef_92 N q d t u := by nlinarith
  have h_le_hyp_8098 : 1 / (polynomialRingsDef_92 N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ h_eq_hyp_3408]; nlinarith [mul_le_mul_of_nonneg_left hK infPlaceFinPlaceDiscrDef.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ matrix_eq_zero_lem_168]; exact hx
  have h_step_hyp_59776 : (absDef_60 N q d t u (j + 2) : ℝ) =
      absDef_60 N q d t u (j + 1) + coreArithmeticDef_2502 N q d t + ((d : ℝ) - 1) * absDef_64 N q d t u (j + 1) := by
    rw [core_arithmetic_eq_lem_14198]; push_cast [Nat.cast_sub hd]; ring
  have h_mem_hyp_3442 : (absDef_64 N q d t u (j + 1) : ℝ) =
      4 * ((absDef_60 N q d t u (j + 1) : ℝ) + coreArithmeticDef_2502 N q d t) + 2 + absDef_366 N q d t u := by
    rw [core_arithmetic_eq_lem_3570]; push_cast; ring
  rw [core_arithmetic_eq_lem_25336 N q d t u hd] at h_mem_hyp_3442
  refine ⟨?_, ?_⟩
  · rw [core_arithmetic_eq_lem_10048]
    exact add_nonneg (core_arithmetic_le_lem_4254 _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) infPlaceFinPlaceDiscrDef.le) (Nat.cast_nonneg _))
  · rw [core_arithmetic_eq_lem_10048, h_step_hyp_59776]
    exact core_arithmetic_le_lem_2926 hd' (core_arithmetic_le_lem_4254 _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (h_mem_hyp_3442.trans (by ring)) h_le_hyp_1094 h_le_hyp_8098 infPlaceFinPlaceDiscrDef hxJ

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
