module
public import Proofs.MvPolynomial.MvpolyMatrixDet82

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2876

open MvPolynomial Matrix

private theorem eq_of_mvpoly_matrix_lem_32 {k σ μ ι : Type} [Field k] [Fintype ι]
    (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (B : Matrix μ ι (MvPolynomial σ k))
    (x : ι → MvPolynomial σ k) (m : μ) : (B.map φ *ᵥ fun i => φ (x i)) m = φ ((B *ᵥ x) m) := by
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem AuxNs3572.of_mvpoly_matrix_lem {k σ μ ι : Type} [Field k] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ k)} {β : ℕ}
    (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) (hψ : ∀ Q, (ψ Q).totalDegree = Q.totalDegree)
    (h : AuxNs3572 (A.map ψ) β) : AuxNs3572 A β := by
  have hsymm : ∀ Q, (ψ.symm Q).totalDegree = Q.totalDegree := fun Q => by
    simpa using (hψ (ψ.symm Q)).symm
  have h_step_14939 : (A.map ψ).map ψ.symm = A := by
    ext i j
    simp
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have hx' : A.map ψ *ᵥ (fun i => ψ (x i)) = 0 := by
      funext m
      rw [eq_of_mvpoly_matrix_lem_32, hx]
      simp
    have aux_sym_3375 : ∀ v ∈ Submodule.span (MvPolynomial σ k)
        {v | A.map ψ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β},
        (fun i => ψ.symm (v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v aux_sym_6589
      induction aux_sym_6589 using Submodule.span_induction with
      | mem v aux_sym_6589 =>
        obtain ⟨hv1, aux_sym_3543⟩ := aux_sym_6589
        apply Submodule.subset_span
        refine ⟨?_, fun i => (hsymm _).trans_le (aux_sym_3543 i)⟩
        funext m
        rw [← h_step_14939, eq_of_mvpoly_matrix_lem_32, hv1]
        simp
      | zero =>
        convert Submodule.zero_mem _ using 1
        funext i
        simp
      | add v w _ _ aux_sym_6589 hw =>
        convert Submodule.add_mem _ aux_sym_6589 hw using 1
        funext i
        simp
      | smul a v _ aux_sym_6589 =>
        convert Submodule.smul_mem _ (ψ.symm a) aux_sym_6589 using 1
        funext i
        simp
    simpa using aux_sym_3375 _ (h1 _ hx')
  · have aux_sym_7719 : ∀ m, ((A.map ψ *ᵥ fun i => ψ (x i)) m).totalDegree ≤ e := by
      intro m
      rw [eq_of_mvpoly_matrix_lem_32, hψ]
      exact he m
    obtain ⟨x', h_step_43394, h_step_11524⟩ := h2 _ e aux_sym_7719
    refine ⟨fun i => ψ.symm (x' i), ?_, fun i => (hsymm _).trans_le (h_step_11524 i)⟩
    funext m
    conv_lhs => rw [← h_step_14939]
    rw [eq_of_mvpoly_matrix_lem_32, h_step_43394, eq_of_mvpoly_matrix_lem_32]
    simp

end aux_sym_5167.AuxNs2876
