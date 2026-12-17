module
public import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq12
public import Proofs.MvPolynomial.MvpolyPolyMatrix23

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2876

open MvPolynomial Matrix Fintype

theorem eq_of_mvpoly_matrix_lem_33 {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem aux_sym_3471 : auxDef_5347 := by
  intro h_step_6588 aux_sym_2075 h_step_52640 n β hβ g k μ ι _ _ _ _ A hsize aux_sym_8921
  classical
  show AuxNs3572 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, h_step_36501, h_step_43949, ha, hc, hdiag, aux_sym_5181⟩ :=
    h_step_52640 k (Fin (n + 1)) μ ι g A (by omega) aux_sym_8921
  obtain ⟨ψ, hψ, h_step_53045⟩ := h_step_6588 k n Δ h_step_36501
  refine AuxNs3572.of_mvpoly_matrix_lem ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine of_mvpoly_matrix_lem_10 aux_sym_2075 hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact h_step_43949
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, eq_of_mvpoly_matrix_lem_33] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [eq_of_mvpoly_matrix_lem_33, aux_sym_5181 _ h1]
    funext m
    simp

end aux_sym_5167.AuxNs2876
