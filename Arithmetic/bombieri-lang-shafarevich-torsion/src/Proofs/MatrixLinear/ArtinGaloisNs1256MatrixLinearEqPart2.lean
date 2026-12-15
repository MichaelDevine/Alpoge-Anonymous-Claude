module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1256

open MvPolynomial Matrix

private theorem matrix_linear_eq_of_mvpoly_poly_lem_544 {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem MatrixLinearNs1432.matrix_linear_prop_of_mvpoly_poly_lem_10 {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : MatrixLinearNs1432 (A.map ψ) β) : MatrixLinearNs1432 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have h_step_hyp_16948 : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [matrix_linear_eq_of_mvpoly_poly_lem_544, hx]
      simp
    have analyticMatrixDef : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v core_arithmetic_eq_lem_15176
      induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
      | mem v core_arithmetic_eq_lem_15176 =>
        obtain ⟨hv1, matrix_linear_eq_lem_4296⟩ := core_arithmetic_eq_lem_15176
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (matrix_linear_eq_lem_4296 i)⟩
        funext m
        rw [← h_step_hyp_16948, matrix_linear_eq_of_mvpoly_poly_lem_544, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ core_arithmetic_eq_lem_15176 hw =>
        convert Submodule.add_mem _ core_arithmetic_eq_lem_15176 hw using 1
        funext i
        simp
      | smul a v _ core_arithmetic_eq_lem_15176 =>
        convert Submodule.smul_mem _ (ψ.symm a) core_arithmetic_eq_lem_15176 using 1
        funext i
        simp
    simpa using analyticMatrixDef _ (h1 _ hx')
  · have matrix_linear_eq_zero_lem_1192 : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [matrix_linear_eq_of_mvpoly_poly_lem_544, hψ]
      exact he m
    obtain ⟨x', h_step_hyp_49042, h_step_hyp_13078⟩ := h2 _ e matrix_linear_eq_zero_lem_1192
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (h_step_hyp_13078 i)⟩
    funext m
    conv_lhs => rw [← h_step_hyp_16948]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_544, h_step_hyp_49042, matrix_linear_eq_of_mvpoly_poly_lem_544]
    simp

end Arithmetic2.ArtinGaloisNs1256
