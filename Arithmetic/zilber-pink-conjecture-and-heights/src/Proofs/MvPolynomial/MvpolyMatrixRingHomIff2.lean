module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule29

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private theorem matrix_complex_iff_of_mvpoly_lem {g M : ℕ} (hM : 0 < M)
    (hfin : matrixDef_340 g M) (aux_sym_4200 : mvpolyMatrixComplexDef_43 g M)
    (huniq : matrixComplexNormDef_13 g) (h_step_6662 : matrixDef_299 g M)
    (R : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) :
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), AuxNs1421 τ →
      eval (matrixComplexDef_134 M τ z) R = 0) ↔ ∀ A v, mvpolyMatrixComplexDef_45 R A v = 0 := by
  constructor
  · intro h A v
    have hc := huniq (M ^ 2) (fun aux_sym_3574 => mvpolyMatrixComplexDef_45 R aux_sym_3574.1 aux_sym_3574.2) (pow_pos hM 2) ?_ ?_
    · exact congrFun hc (A, v)
    · rintro ⟨A', v'⟩ aux_sym_8036
      have hne' : ∑ m ∈ R.support, R.coeff m * matrixComplexSumDef_21 m A' v' ≠ 0 := aux_sym_8036
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      exact (h_step_6662 hfin hM m A' v').2 (right_ne_zero_of_mul hm)
    · intro τ z hτ
      have hs := aux_sym_4200 hM R τ z hτ
      rw [h τ z hτ] at hs
      exact hs
  · intro h τ z hτ
    obtain ⟨-, hs⟩ := aux_sym_4200 hM R τ z hτ
    have h0 : HasSum (fun aux_sym_3574 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        mvpolyMatrixComplexDef_45 R aux_sym_3574.1 aux_sym_3574.2 * matrixComplexExpDef_10 aux_sym_3574.1 aux_sym_3574.2 τ z) 0 := by
      simp [h]
    exact hs.unique h0

theorem aux_lem_13616 : auxDef_5402 := by
  intro g M hM hcomp hfin aux_sym_4200 huniq h_step_6662 h_step_36023 htc φ k hk hφ σ hσ P h_step_56115
  have key := fun R => matrix_complex_iff_of_mvpoly_lem hM hfin aux_sym_4200 huniq h_step_6662 R
  calc P ∈ mvpolyIdealComplexDef_17 g M
      ↔ ∀ d e A v, mvpolyMatrixComplexDef_45 (complexDef_331 d e P) A v = 0 := by
        rw [hcomp]
        exact forall₂_congr fun d e => key _
    _ ↔ ∀ d e A v, mvpolyMatrixComplexDef_45 (complexDef_331 d e
          (mvpolyAlgHomComplexDef_3 σ (complexExpSumDef_5 M k) (P.map (φ : ℂ →+* ℂ)))) A v = 0 := by
        refine forall₄_congr fun d e A v => ?_
        rw [htc, h_step_36023 φ k hk hφ σ hσ, map_eq_zero_iff φ φ.injective]
    _ ↔ mvpolyAlgHomComplexDef_3 σ (complexExpSumDef_5 M k) (P.map (φ : ℂ →+* ℂ)) ∈ mvpolyIdealComplexDef_17 g M := by
        rw [hcomp]
        exact (forall₂_congr fun d e => key _).symm

end aux_sym_5167.aux_sym_6953

end
