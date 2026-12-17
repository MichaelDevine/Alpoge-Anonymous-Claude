module

public import Proofs.NumberField.NumberFieldMvpolyPoly105

@[expose] public section

namespace AuxNs3019

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def finsuppDef_33 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma aux_injective_lem_123 (D : ℕ) :
    Function.Injective (finsuppDef_33 (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [finsuppDef_33] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [finsuppDef_33] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma coeff_eq_lem_93 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (mvpolySumDef_24 D b).coeff m = ∑ k, if finsuppDef_33 k = m then b k else 0 := by
  unfold mvpolySumDef_24
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [finsuppDef_33]
  congr 1
  exact mul_one _

private lemma coeff_eq_lem_11 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (mvpolySumDef_24 D b).coeff (finsuppDef_33 k) = b k := by
  rw [coeff_eq_lem_93, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(aux_injective_lem_123 D).ne hk']
  · simp

private lemma coeff_eq_zero_lem_47 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), finsuppDef_33 k ≠ m) :
    (mvpolySumDef_24 D b).coeff m = 0 := by
  rw [coeff_eq_lem_93]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma aux_le_lem_8479 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (mvpolySumDef_24 D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), finsuppDef_33 k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [finsuppDef_33] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [finsuppDef_33] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (coeff_eq_zero_lem_47 D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma aux_lem_28245 (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    mvpolyCoeffDef_11 H (mvpolySumDef_24 D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), finsuppDef_33 k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, coeff_eq_lem_11 D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using coeff_eq_zero_lem_47 D _ m h, by simpa using hH⟩

private lemma aux_le_lem_10529 (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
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
        have aux_sym_4030 : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul aux_sym_4030 hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem aux_lem_8491 : mvpolyPrimeDef_11 := by
  intro h_step_36023 h_step_16059 h_step_47478 p hp h_step_9323
  obtain ⟨A, hA, aux_sym_5181⟩ := h_step_47478 h_step_36023 h_step_16059 p 99999 (10 ^ 9) hp h_step_9323 (by norm_num) (by norm_num)
  have h_step_15800 : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have h_step_5765 : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, aux_sym_9449, htA, aux_sym_1982⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [h_step_15800, h_step_5765]; norm_num)
      (by rw [h_step_15800]; norm_num)
  rw [h_step_15800, h_step_5765] at aux_sym_1982
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (aux_sym_1982.trans ?_)
    exact aux_le_lem_10529 p hp.two_le _ hAn
  refine ⟨mvpolySumDef_24 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    aux_lem_28245 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact aux_sym_9449 (funext h)
    intro h
    have := coeff_eq_lem_11 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (aux_le_lem_8479 99999 _ i) (by norm_num)
  · refine (aux_sym_5181 _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end AuxNs3019
