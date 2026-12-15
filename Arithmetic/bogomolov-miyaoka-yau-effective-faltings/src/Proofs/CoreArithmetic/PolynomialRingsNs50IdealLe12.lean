import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

variable {R : Type} [CommRing R] {g : ℕ}

private theorem ideal_le_lem_12 {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem coeff_sum_eq_lem_36 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (v : Fin (2 * g) → R)
    (core_arithmetic_eq_lem_15176 : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.card_le_of_prime_lem_16) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.mvpoly_poly_submodule_exists_lem_28 k hk k hk]
  · intro h _ coeff_ne_zero_of_val_lem
    by_cases hh : h.1 ∈ C.card_le_of_prime_lem_16
    · rw [core_arithmetic_eq_lem_15176 h hh, zero_mul]
    · have h_ne_hyp_194 : (k : ℕ) ≠ h := fun e => coeff_ne_zero_of_val_lem (Fin.ext e.symm)
      simp [hC.mvpoly_poly_submodule_exists_lem_28 h hh k hk, h_ne_hyp_194]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem core_arithmetic_eq_zero_of_sum_lem_10 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (v : Fin (2 * g) → R)
    (core_arithmetic_eq_lem_15176 : ∀ h : Fin (2 * g), h.1 ∈ C.card_le_of_prime_lem_16 → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.card_le_of_prime_lem_16
  · exact core_arithmetic_eq_lem_15176 k hk
  · rw [← coeff_sum_eq_lem_36 hC v core_arithmetic_eq_lem_15176 k hk, hsum]
    rfl

private theorem sum_eq_lem_1060 (C : CoreArithmeticNs2430 R g) (b b' : Fin (2 * g) → R) :
    C.polynomial_rings_eq_lem_74 b' = C.polynomial_rings_eq_lem_74 b + ∑ h, (b' h - b h) • C.f h := by
  simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem core_arithmetic_eq_zero_of_matrix_det_lem_4 {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (core_arithmetic_eq_lem_15176 : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) core_arithmetic_eq_lem_15176
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem ArtinGaloisNs922 : IsCoreArithmeticEqPred48 := by
  intro hS val_fld_5846 hN R _ g C C' C'' S I b b' hg h_step_hyp_47216 hC hI hbb' h_sum_hyp_126 h_step_hyp_20222
  obtain ⟨⟨polynomial_rings_eq_lem_496, h_eq_hyp_4094, h_step_hyp_28376, Φ, hΦ, h_step_hyp_11622⟩, h_step_hyp_23356, h_step_hyp_46872⟩ := h_sum_hyp_126
  obtain ⟨⟨h_ne_zero_hyp_1856, h_step_hyp_25352, h_step_hyp_28378, Ψ, hΨ, h_step_hyp_21758⟩, h_step_hyp_5550, -⟩ := h_step_hyp_20222
  have h_step_hyp_7510 : IsCoeffEqZeroPred6 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.val_fld_4804 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.val_fld_4804 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.MatrixLinearNs62 C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨h_step_hyp_7510, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have h_step_hyp_36284 := val_fld_5846 R g C' hg h_step_hyp_47216 h_eq_hyp_4094
  obtain ⟨b'', h_eq_hyp_5870, h_step_hyp_4862⟩ := h_step_hyp_36284.2 C'' (Φ.symm.trans Ψ) h_step_hyp_25352 hiso h_step_hyp_5550.1
  rw [h_step_hyp_28378] at h_eq_hyp_5870
  have matrix_eq_lem_224 : C'.polynomial_rings_eq_lem_74 b'' = Φ (C.polynomial_rings_eq_lem_74 b') := by
    have h1 : Ψ (Φ.symm (C'.polynomial_rings_eq_lem_74 b'')) = Ψ (C.polynomial_rings_eq_lem_74 b') := by
      rw [h_step_hyp_21758]
      simpa using h_step_hyp_4862
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.polynomial_rings_eq_lem_74 b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, h_step_hyp_23356.1]
    rw [e1, sum_eq_lem_1060 C b b', map_add, h_step_hyp_11622] at matrix_eq_lem_224
    exact add_left_cancel matrix_eq_lem_224
  have h_step_hyp_3652 : ∀ h : Fin (2 * g), h.1 ∈ C'.card_le_of_prime_lem_16 → b'' h = 0 := h_eq_hyp_5870.1
  have h_mem_hyp_1088 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.card_le_of_prime_lem_16
    · rw [h_step_hyp_3652 k hk]
      exact I.zero_mem
    · rw [← coeff_sum_eq_lem_36 h_eq_hyp_4094 b'' h_step_hyp_3652 k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [core_arithmetic_eq_lem_21502, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', h_step_hyp_8960, -, matrixLinearDef_1242⟩ :=
    hN R g C' I b'' hg h_step_hyp_47216 h_eq_hyp_4094 h_step_hyp_23356.1 (ideal_le_lem_12 hI) h_mem_hyp_1088 h_step_hyp_3652
  rw [h_step_hyp_28376] at h_step_hyp_8960
  have h_step_hyp_47494 : C''' = C'' := (h_step_hyp_36284.1 S b'' C'' h_eq_hyp_5870).2.1 C''' h_step_hyp_8960
  subst h_step_hyp_47494
  have h_step_hyp_14332 : ∀ k : Fin (2 * g), k.1 ∉ C'.card_le_of_prime_lem_16 → ∑ h', b'' h' * C'.derivDef_2 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.card_le_of_prime_lem_16 := by rwa [h_step_hyp_28378, ← h_step_hyp_28376]
    have hmem := matrixLinearDef_1242 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.coeff_tot_deg_le_of_abs_lem k.1 = 0 := h_step_hyp_5550.2 k.1 k.2 hk''
    have e2 : C'.coeff_tot_deg_le_of_abs_lem k.1 = 0 := h_step_hyp_23356.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have core_arithmetic_eq_lem_15176 : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.card_le_of_prime_lem_16} => C'.derivDef_2 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← h_step_hyp_14332 k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.card_le_of_prime_lem_16)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.card_le_of_prime_lem_16}, b'' h.1 = 0 :=
      fun h => h_step_hyp_3652 h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have witt_subspace_eq_zero_lem_174 := core_arithmetic_eq_zero_of_matrix_det_lem_4 h_step_hyp_46872 core_arithmetic_eq_lem_15176
  have h_eq_hyp_5382 : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.card_le_of_prime_lem_16
    · exact h_step_hyp_3652 k hk
    · exact congrFun witt_subspace_eq_zero_lem_174 ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, h_eq_hyp_5382]
    simp
  have hvb := core_arithmetic_eq_zero_of_sum_lem_10 hC (fun h => b' h - b h)
    (fun h hh => by simp [polynomial_rings_eq_lem_496 h hh, h_ne_zero_hyp_1856 h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
