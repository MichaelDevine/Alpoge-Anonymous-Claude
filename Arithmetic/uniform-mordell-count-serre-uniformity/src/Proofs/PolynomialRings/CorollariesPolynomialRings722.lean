module

public import Proofs.AbelianHeights.CorollariesMvpolyPoly606

@[expose] public section

namespace Corollaries

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def polynomialRingsDef_722 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma inj_prop_lem_78 (D : ℕ) :
    Function.Injective (polynomialRingsDef_722 (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [polynomialRingsDef_722] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [polynomialRingsDef_722] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma coeff_eq_lem_476 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (mvpolyPolyDef_606 D b).coeff m = ∑ k, if polynomialRingsDef_722 k = m then b k else 0 := by
  unfold mvpolyPolyDef_606
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [polynomialRingsDef_722]
  congr 1
  exact mul_one _

private lemma coeff_eq_lem_70 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (mvpolyPolyDef_606 D b).coeff (polynomialRingsDef_722 k) = b k := by
  rw [coeff_eq_lem_476, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(inj_prop_lem_78 D).ne hk']
  · simp

private lemma coeff_eq_zero_lem_268 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), polynomialRingsDef_722 k ≠ m) :
    (mvpolyPolyDef_606 D b).coeff m = 0 := by
  rw [coeff_eq_lem_476]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma deg_le_lem_60 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (mvpolyPolyDef_606 D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), polynomialRingsDef_722 k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [polynomialRingsDef_722] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [polynomialRingsDef_722] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (coeff_eq_zero_lem_268 D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma polynomial_rings_eq_of_abs_lem_18 (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    IsCoeffAbsMvpolyExistsPred H (mvpolyPolyDef_606 D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), polynomialRingsDef_722 k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, coeff_eq_lem_70 D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using coeff_eq_zero_lem_268 D _ m h, by simpa using hH⟩

private lemma polynomial_rings_le_lem_1928 (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
    (ha : a ≤ (p : ℝ) ^ (10 * 10 ^ 9)) :
    (((10 ^ 10 : ℕ) : ℝ) * max 1 a) ^ (((4 * 10 ^ 9 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) - (4 * 10 ^ 9 : ℕ)))
      ≤ (p : ℝ) ^ 10 ^ 11 := by
  rw [show ((10 ^ 10 : ℕ) : ℝ) = 10 ^ 10 by norm_num,
    show ((4 * 10 ^ 9 : ℕ) : ℝ) = 4 * 10 ^ 9 by norm_num]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : max 1 a ≤ (p : ℝ) ^ (10 * 10 ^ 9) := max_le (one_le_pow₀ hp1) ha
  have hx : (1 : ℝ) ≤ 10 ^ 10 * max 1 a := by
    have := le_max_left (1 : ℝ) a
    nlinarith
  calc ((10 ^ 10 : ℝ) * max 1 a) ^ ((4 * 10 ^ 9 : ℝ) / (10 ^ 10 - 4 * 10 ^ 9))
      ≤ ((10 ^ 10 : ℝ) * max 1 a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = 10 ^ 10 * max 1 a := Real.rpow_one _
    _ ≤ (p : ℝ) ^ 34 * (p : ℝ) ^ (10 * 10 ^ 9) := by
        have complex_analytic_lt_lem_12 : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul complex_analytic_lt_lem_12 hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem polynomial_rings_eq_lem_1832 : IsMvpolyPolyPrimeExistsPred30 := by
  intro h_step_hyp_40776 h_step_hyp_18170 h_eq_hyp_8270 p hp h_step_hyp_10608
  obtain ⟨A, hA, det_exists_lem_30⟩ := h_eq_hyp_8270 h_step_hyp_40776 h_step_hyp_18170 p 99999 (10 ^ 9) hp h_step_hyp_10608 (by norm_num) (by norm_num)
  have h_card_hyp_42 : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have h_card_le_hyp_32 : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, matrix_linear_exists_lem_1318, htA, core_arithmetic_eq_lem_4152⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [h_card_hyp_42, h_card_le_hyp_32]; norm_num)
      (by rw [h_card_hyp_42]; norm_num)
  rw [h_card_hyp_42, h_card_le_hyp_32] at core_arithmetic_eq_lem_4152
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (core_arithmetic_eq_lem_4152.trans ?_)
    exact polynomial_rings_le_lem_1928 p hp.two_le _ hAn
  refine ⟨mvpolyPolyDef_606 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    polynomial_rings_eq_of_abs_lem_18 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact matrix_linear_exists_lem_1318 (funext h)
    intro h
    have := coeff_eq_lem_70 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (deg_le_lem_60 99999 _ i) (by norm_num)
  · refine (det_exists_lem_30 _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end Corollaries
