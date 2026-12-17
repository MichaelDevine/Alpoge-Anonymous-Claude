module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private theorem matrix_norm_of_complex_lem (hM : 0 < M) (aux_sym_4200 : matrixComplexNormDef_6 g M)
    (m : (aux_sym_10374 g M ⊕ aux_sym_10374 g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hτ : AuxNs1421 τ) :
    Summable (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖matrixComplexSumDef_21 m aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z‖) ∧
      HasSum (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          matrixComplexSumDef_21 m aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z)
        (eval (matrixComplexDef_134 M τ z) (monomial m 1)) := by
  obtain ⟨hs, hh⟩ := aux_sym_4200 hM m τ z hτ
  set f : (auxDef_9213 m → Fin g → ℤ) → ℂ := fun n =>
    complexExpSumDef_4 n * matrixComplexExpDef_10 (matrixSumDef_12 n) (sumDef_227 n) τ z with hf
  let F : (auxDef_9213 m → Fin g → ℤ) → Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) :=
    fun n => (matrixSumDef_12 n, sumDef_227 n)
  have key : ∀ aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      ∑' b : F ⁻¹' {aux_sym_3574}, f b =
        matrixComplexSumDef_21 m aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z := by
    intro aux_sym_3574
    let e : F ⁻¹' {aux_sym_3574} ≃
        {n : auxDef_9213 m → Fin g → ℤ //
          matrixSumDef_12 n = aux_sym_3574.1 ∧ sumDef_227 n = aux_sym_3574.2} :=
      Equiv.subtypeEquivRight fun n => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, F, Prod.ext_iff]
    rw [matrixComplexSumDef_21, ← tsum_mul_right]
    calc ∑' b : F ⁻¹' {aux_sym_3574}, f b
        = ∑' b : F ⁻¹' {aux_sym_3574}, complexExpSumDef_4 (e b).1 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z := by
          refine tsum_congr fun b => ?_
          have hb : F b.1 = aux_sym_3574 := b.2
          simp only [hf, e, Equiv.subtypeEquivRight_apply_coe]
          rw [show matrixSumDef_12 b.1 = aux_sym_3574.1 from congrArg Prod.fst hb,
            show sumDef_227 b.1 = aux_sym_3574.2 from congrArg Prod.snd hb]
      _ = _ := e.tsum_eq fun n => complexExpSumDef_4 n.1 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z
  have hsum := hh.tsum_fiberwise F
  have hnorm := hs.hasSum.tsum_fiberwise F
  simp only [key] at hsum
  refine ⟨?_, hsum⟩
  refine hnorm.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun aux_sym_3574 => ?_
  rw [← key]
  exact norm_tsum_le_tsum_norm (hs.subtype _)

private theorem coeff_eval_eq_of_mvpoly_lem_9 {σ : Type*} (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  rw [eval_eq]
  simp [eval_monomial, Finsupp.prod]

theorem aux_lem_6680 : auxDef_6104 := by
  intro g M h_step_50799 aux_sym_4200 hM P τ z hτ
  have hmono := fun m => matrix_norm_of_complex_lem hM aux_sym_4200 m τ z hτ
  have h_step_12338 : ∀ aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      mvpolyMatrixComplexDef_45 P aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z =
        ∑ m ∈ P.support,
          P.coeff m * (matrixComplexSumDef_21 m aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z) := by
    intro aux_sym_3574
    simp only [mvpolyMatrixComplexDef_45, Finset.sum_mul, mul_assoc]
  simp only [h_step_12338]
  rw [coeff_eval_eq_of_mvpoly_lem_9]
  refine ⟨?_, hasSum_sum fun m _ => (hmono m).2.mul_left (P.coeff m)⟩
  refine (summable_sum (s := P.support) fun m _ =>
    ((hmono m).1.mul_left ‖P.coeff m‖)).of_nonneg_of_le (fun _ => norm_nonneg _) fun aux_sym_3574 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end aux_sym_5167.aux_sym_6953
