import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbs

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

private theorem deriv_eq_of_diff_lem_22 {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have h_step_hyp_45128 : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [h_step_hyp_45128]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem polynomial_rings_eq_of_matrix_lem_116 {g M : ℕ} (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : Siegel τ) :
    CoreArithmeticNs2522.detDef_32 M I (τ, z) =
      matrixDef_878 M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have h_eq_hyp_8270 : (of fun s t : Option (Fin g) =>
      CoreArithmeticNs2522.derivAbsDef_20 M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (matrixDef_362 M τ z (I s)) fun j =>
        fderiv ℂ (fun w => matrixDef_362 M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [CoreArithmeticNs2522.derivAbsDef_20, CoreArithmeticNs2522.derivAbsDef_14]
    | some j =>
      have hdiff := matrix_linear_eq_lem_3716 g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [CoreArithmeticNs2522.derivAbsDef_20]
      simp only [CoreArithmeticNs2522.derivAbsDef_14, Sum.elim_inr]
      rw [deriv_eq_of_diff_lem_22 hdiff j, div_eq_mul_inv]
  unfold CoreArithmeticNs2522.detDef_32 matrixDef_878
  rw [h_eq_hyp_8270, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem core_arithmetic_eq_lem_11774 : IsPolynomialRingsExistsPred380 := by
  intro g
  obtain ⟨N, hN, h⟩ := CoreArithmeticNs2522.polynomial_rings_eq_lem_5964 g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : CoreArithmeticNs2522.PolynomialRingsStruct48 g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * CoreArithmeticNs2522.derivAbsDef_14 M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * matrixDef_668 M τ c)
        (fun c => (t : ℂ) * matrixDef_362 M τ z c) := by
    funext r
    cases r <;> simp [CoreArithmeticNs2522.derivAbsDef_14]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, polynomial_rings_eq_of_matrix_lem_116 I z hτ] at key
  exact key

end Arithmetic2.AbelianHeights
