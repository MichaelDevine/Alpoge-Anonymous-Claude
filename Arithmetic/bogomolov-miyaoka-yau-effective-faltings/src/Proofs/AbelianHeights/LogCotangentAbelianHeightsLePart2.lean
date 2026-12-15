module
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly616
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField IsDedekindDomain GeneratedCotangent

theorem abelian_heights_le_lem_192 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    polynomialRingsDef_450 G ((EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[j] (EffectiveForm.polynomialRingsDef_1238 g)) ≤ G' g := by
  have h := (core_arithmetic_le_lem_3046 matrix_eq_zero_lem_168 g 0 j hj).1
  simp only [Arithmetic2.V.EffectiveForm.wittSubspaceDef_390, add_zero] at h
  refine le_trans ?_ h
  unfold polynomialRingsDef_450 EffectiveForm.coreArithmeticDef_1032
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem PolynomialRingsNs1216.abelian_heights_le_of_mvpoly_poly_lem_22 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end Corollaries.LogCotangent
