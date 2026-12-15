import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem core_arithmetic_eq_lem_19578 (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * mvpoly_poly_coeff_ne_zero_lem D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, hc] <;> ring

theorem core_arithmetic_eq_lem_9632 {a : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) : ArtinGaloisNs1284.CoreArithmeticOneNs D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨polynomial_rings_le_lem_1078, matrix_linear_le_lem_2040, ?_⟩, fun k l artin_galois_exists_lem_838 => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using core_arithmetic_le_lem_1400
  · have : mvpoly_poly_coeff_ne_zero_lem D ![a 0, a 2, a 1, a 3] k l = mvpoly_poly_coeff_ne_zero_lem D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [mvpoly_poly_coeff_ne_zero_lem]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem core_arithmetic_prop_lem_3396 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) :
    ArtinGaloisNs1284.CoreArithmeticOneNs D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, m⟩ := s
  have h_step_hyp_21172 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have witt_subspace_eq_lem_2668 : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using polynomial_rings_le_lem_1078, ?_⟩, fun k l artin_galois_exists_lem_838 => ?_⟩
  · simp [witt_subspace_eq_lem_2668]; linear_combination e
  · fin_cases k <;> simp [n, h_step_hyp_21172]
  · simp [witt_subspace_eq_lem_2668]; intro h; exact core_arithmetic_le_lem_1400 (by linear_combination h)
  · simp [witt_subspace_eq_lem_2668]; intro h; exact matrix_linear_le_lem_2040 (by linear_combination h)
  · rw [core_arithmetic_eq_lem_19578 a ζ hc]
    have core_arithmetic_eq_lem_15176 : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [h_step_hyp_21172]
    refine mul_ne_zero (mul_ne_zero (core_arithmetic_eq_lem_15176 k) (core_arithmetic_eq_lem_15176 l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem core_arithmetic_prop_lem_1364 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) (i : Fin 3) :
    ArtinGaloisNs1284.CoreArithmeticOneNs D (ArtinGaloisNs1284.lin_indep_exists_lem ζ i a) := by
  fin_cases i
  · exact s
  · exact core_arithmetic_eq_lem_9632 s
  · exact core_arithmetic_prop_lem_3396 hz hc s

theorem core_arithmetic_prop_lem_958 [CharZero K] {a : Fin 4 → F} (hf : IsDerivNormExistsPred D) (w : ArtinGaloisNs1284.MatrixLinearNs758) (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) :
    ArtinGaloisNs1284.IsArtinGaloisNePred2 K a := by
  obtain ⟨e, n, ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination h)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination h)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination h)
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination -h)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination -h)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination -h)
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination e + h)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination e + h)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination e + h)
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination h - e)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination h - e)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination h - e)
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination -h - e)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination -h - e)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination -h - e)
        | exact fun h => matrix_linear_le_lem_2040 (by linear_combination e - h)
        | exact fun h => polynomial_rings_le_lem_1078 (by linear_combination e - h)
        | exact fun h => core_arithmetic_le_lem_1400 (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end Arithmetic2.ArtinGaloisNs780
