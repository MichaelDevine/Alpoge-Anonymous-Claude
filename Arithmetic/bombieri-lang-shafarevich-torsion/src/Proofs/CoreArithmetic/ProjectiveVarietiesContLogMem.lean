import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.ConvexMeasure.ConvexMeasureNs1352AbsExistsPred256
set_option autoImplicit false

open Metric Filter Topology Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

theorem cont_log_mem_lem : IsAbelianHeightsExistsPred226 → ArtinGaloisNs1422 → IsExpLePred14 → IsMvpolyPolyContExistsPred2 := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ abelianHeightsDef_526 hK h_ne_zero_hyp_52 core_arithmetic_eq_lem_15176 => ConvexMeasureNs1352.matrix_linear_prop_of_matrix_lem abelianHeightsDef_526 hK h_ne_zero_hyp_52 core_arithmetic_eq_lem_15176 fun G MatrixLinearNs1222 hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (MatrixLinearNs1222 y).ne'
  have wt : ConvexMeasureNs1542 (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.val_fld_6448 p _ _ isOpen_ball wt).1 fun y hy ψ hψ IsMatrixLinearLePred76 v => ?_).2 w₀ u
    fun ζ hζ => ConvexMeasureNs1352.convex_measure_mem_of_norm_lem_2 w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) IsMatrixLinearLePred76 ?_
  simp only [Real.exp_log (MatrixLinearNs1222 _)]
  exact (hG y hy).2 v

end ProjectiveVarieties
