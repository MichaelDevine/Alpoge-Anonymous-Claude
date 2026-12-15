import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticDvd
import Proofs.CoreArithmetic.CoreArithmeticUnitPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

private theorem polynomial_rings_eq_of_matrix_lem_116 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : Siegel τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → CoreArithmeticNs3768 g M) :
    detDef_32 M f (τ, z) = matrixDef_878 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (matrixDef_362 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => matrixDef_362 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixDef_878, ← e, detDef_32]
  congr 1
  ext s t
  cases t with
  | none => simp [derivAbsDef_20, derivAbsDef_14]
  | some j =>
    have d := ((diff_eq_lem_16 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, derivAbsDef_20, derivAbsDef_14, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem polynomial_rings_eq_lem_1484 : IsMatrixLinearExistsPred394 := by
  intro g
  refine ⟨polynomialRingsDef_48 g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((core_arithmetic_dvd_lem_78 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold polynomialRingsDef_48 coreArithmeticDef_1530 polynomialRingsDef_776
  positivity

theorem polynomial_rings_eq_lem_2050 : IsPolynomialRingsExistsPred380 := by
  intro g
  obtain ⟨N, hN, h⟩ := polynomial_rings_eq_lem_5964 g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← polynomial_rings_eq_of_matrix_lem_116 hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end CoreArithmeticNs2522
