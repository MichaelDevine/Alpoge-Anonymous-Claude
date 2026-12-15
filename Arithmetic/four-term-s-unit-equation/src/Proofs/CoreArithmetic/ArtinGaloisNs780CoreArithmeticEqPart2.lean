import Proofs.SchemesCurves.ArtinGaloisNs780AbsSumNe

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem core_arithmetic_eq_lem_2282 (a : Fin 4 → F) (h : a 3 ≠ 0) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => a k / a 3) i j = mvpoly_poly_coeff_ne_zero_lem D a i j / a 3 ^ 2 := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem core_arithmetic_eq_lem_10578 {a : Fin 4 → F} (s : ArtinGaloisNs1284.CoreArithmeticOneNs D a) : ArtinGaloisNs1284.CoreArithmeticOneNs D (fun k => a k / a 3) := by
  have h3 := s.ne 3
  refine ⟨?_, fun i => div_ne_zero (s.ne i) h3, ?_, fun i j hij => ?_⟩
  · simp only [div_pow]
    rw [← add_div, ← add_div, s.eq]
  · obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := s.off
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_pow]; intro e; exact matrix_linear_le_lem_2040 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; intro e; exact polynomial_rings_le_lem_1078 (by field_simp at e; linear_combination e)
    · simp only [div_pow]; rw [← add_div]; exact div_ne_zero core_arithmetic_le_lem_1400 (pow_ne_zero _ h3)
  · rw [core_arithmetic_eq_lem_2282 a h3]; exact div_ne_zero (s.core_arithmetic_exists_lem_1016 i j hij) (pow_ne_zero _ h3)

theorem core_arithmetic_eq_lem_17828 (a : Fin 4 → F) (z : K) (c : Fin 4 → K) (i j : Fin 4) :
    mvpoly_poly_coeff_ne_zero_lem D (fun k => algebraMap K F (c k) * a k) i j = algebraMap K F (c i * c j) * mvpoly_poly_coeff_ne_zero_lem D a i j := by
  simp only [mvpoly_poly_coeff_ne_zero_lem, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, map_mul]
  ring

end
end Arithmetic2.ArtinGaloisNs780
