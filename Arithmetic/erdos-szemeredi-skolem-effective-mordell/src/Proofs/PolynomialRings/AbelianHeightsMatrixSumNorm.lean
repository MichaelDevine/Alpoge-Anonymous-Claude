module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearStruct240

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem matrix_has_sum_norm_eq_lem (hM : 0 < M) (matrix_linear_eq_lem_5150 : IsMatrixHasSumNormLtPred g M)
    (m : (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : Siegel τ) :
    Summable (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖matrixDef_918 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z‖) ∧
      HasSum (fun MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          matrixDef_918 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z)
        (eval (matrixDef_648 M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := matrix_linear_eq_lem_5150 hM m τ z hτ
  set f : (MatrixLinearStruct240 m → Fin g → ℤ) → ℂ := fun n =>
    matrixLinearDef_664 n * matrixDef_388 (matrixDef_624 n) (matrixLinearDef_1524 n) τ z with hf
  let F : (MatrixLinearStruct240 m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (matrixDef_624 n, matrixLinearDef_1524 n)
  have key : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {MatrixLinearOneNs2}, f b =
        matrixDef_918 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z := by
    intro MatrixLinearOneNs2
    let e : F ⁻¹' {MatrixLinearOneNs2} ≃
        {n : MatrixLinearStruct240 m → Fin g → ℤ //
          matrixDef_624 n = MatrixLinearOneNs2.1 ∧ matrixLinearDef_1524 n = MatrixLinearOneNs2.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [matrixDef_918, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {MatrixLinearOneNs2}, f b
        = ∑' b : F ⁻¹' {MatrixLinearOneNs2}, matrixLinearDef_664 (e b).1 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = MatrixLinearOneNs2 := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show matrixDef_624 b.1 = MatrixLinearOneNs2.1 from congrArg Prod.fst hb,
            show matrixLinearDef_1524 b.1 = MatrixLinearOneNs2.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => matrixLinearDef_664 n.1 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun MatrixLinearOneNs2 => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem supp_coeff_mem_of_mvpoly_poly_lem_104 {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem polynomial_rings_eq_lem_1430 : IsMatrixLinearEqPred840 := by
  intro g M h_step_hyp_57384 matrix_linear_eq_lem_5150 hM P τ z hτ
  have hmono := fun m => matrix_has_sum_norm_eq_lem hM matrix_linear_eq_lem_5150 m τ z hτ
  have h_abs_hyp_36 : ∀ MatrixLinearOneNs2 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mvpolyPolyDef_1262 P MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (matrixDef_918 m MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 * matrixDef_388 MatrixLinearOneNs2.1 MatrixLinearOneNs2.2 τ z) := by
    intro MatrixLinearOneNs2
    simp only [mvpolyPolyDef_1262, Finset.sum_mul, mul_assoc]
  simp only [h_abs_hyp_36]
  rw [supp_coeff_mem_of_mvpoly_poly_lem_104]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun MatrixLinearOneNs2 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end Arithmetic2.AbelianHeights
