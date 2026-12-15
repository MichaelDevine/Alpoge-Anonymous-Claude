import Proofs.CoreArithmetic.ArtinGaloisNs780CoreArithmeticExistsPart5

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

variable {C : CoreArithmeticNs104 K t} {μ φ a δ : coreArithmeticDef_1030 K t}
namespace MatrixLinearNs1586

theorem core_arithmetic_eq_lem_25206 (N : MatrixLinearNs1586 C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : coreArithmeticDef_1030 K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem polynomial_rings_eq_lem_2330 (N : MatrixLinearNs1586 C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 = μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := core_arithmetic_exists_lem_54 μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem core_arithmetic_le_lem_6836 (N : MatrixLinearNs1586 C μ φ a δ) (k₀ : A) :
    polynomial_rings_eq_lem_2 (matrixLinearDef_936 C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (polynomial_rings_eq_lem_2 (μ ^ 8 * φ ^ 4)) (polynomial_rings_eq_lem_2 (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.polynomial_rings_eq_lem_2330
  have hP := N.core_arithmetic_eq_lem_25206
  have e1 : matrixLinearDef_936 C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold matrixLinearDef_936
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact polynomial_rings_eq_lem_2428 ((schemes_curves_le_lem_272 _ _).trans (le_max_left _ _)) ((schemes_curves_le_lem_254 _ _).trans (le_max_right _ _))
end MatrixLinearNs1586

end Arithmetic2.ArtinGaloisNs780
