module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearEqPart2
public import Proofs.MatrixLinear.ArtinGaloisNs1256MvpolyPolyMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1256

open MvPolynomial Matrix Fintype

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1270 {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem polynomial_rings_eq_lem_2184 : IsMatrixLinearEqPred712 := by
  intro h_step_hyp_7510 log_height_le_lem_26 h_step_hyp_59492 n β hβ g k μ ι _ _ _ _ A hsize IsPolyCoeffNatDegLePred6
  classical
  show MatrixLinearNs1432 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, h_le_hyp_10234, h_tot_deg_le_hyp_74, ha, hc, hdiag, det_exists_lem_30⟩ :=
    h_step_hyp_59492 k (Fin (n + 1)) μ ι g A (by omega) IsPolyCoeffNatDegLePred6
  obtain ⟨ψ, hψ, h_step_hyp_59930⟩ := h_step_hyp_7510 k n Δ h_le_hyp_10234
  refine MatrixLinearNs1432.matrix_linear_prop_of_mvpoly_poly_lem_10 ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine matrix_linear_prop_of_mvpoly_poly_lem_160 log_height_le_lem_26 hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact h_tot_deg_le_hyp_74
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, polynomial_rings_eq_of_mvpoly_poly_lem_1270] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1270, det_exists_lem_30 _ h1]
    funext m
    simp

end Arithmetic2.ArtinGaloisNs1256
