import Proofs.MatrixLinear.OptimalSubvarietiesEuclideanPlaneR2
import Proofs.MatrixLinear.MatrixLinearNs2536CoeffAbsSum

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology Set

theorem core_arithmetic_eq_lem_24616 (h4 : IsDetIffPred6) (h_dvd_hyp_98 : IsMatrixLinearExistsPred552) : IsMvpolyPolyDerivExistsPred24 := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := h_dvd_hyp_98 g r 𝔩 T₀ hN
  have diff_det_eq_of_matrix_lem_6 : (matrixLinearDef_1116 T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, matrixLinearDef_1116 T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [matrixLinearDef_1116, matrixDef_106]
  obtain ⟨𝒬, h1, h2⟩ := MatrixLinearNs2536.matrix_linear_prop_of_analytic_lin_indep_lem (matrixLinearDef_1116 T₀) diff_det_eq_of_matrix_lem_6 T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.matrix_linear_eq_lem_6810 hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := hC.rat c hc
      exact ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩)
    (submodule_abs_mem_lem_20 𝔩 T₀ : Set (ArtinGaloisNs1088 (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end OptimalSubvarieties
