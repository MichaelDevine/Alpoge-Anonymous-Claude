import Proofs.MatrixLinear.CoreArithmeticNs2568AbsLe164
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
section h_step_hyp_50080
variable {K : Type} [Field K] (v : Val K)
end h_step_hyp_50080
section h_step_hyp_24294
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end h_step_hyp_24294
section h_step_hyp_36204
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) (v : Val K)
end h_step_hyp_36204
section h_step_hyp_5520
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K]
end h_step_hyp_5520
section coreArithmeticDef_2390
variable {n n' : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (IsPolynomialRingsEqPred490 n K)}
  (R : MatrixLinearNs932 L T) (v : Val K)
end coreArithmeticDef_2390
theorem matrix_linear_eq_lem_10646 [PureShimuraBounds.T.Sc] : PureShimura.CoreArithmeticNs2568.T.MatrixLinearNs1840 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_eq_hyp_5822⟩, ⟨hps, polynomial_rings_eq_lem_5442, -⟩, ⟨hbe, h_step_hyp_46502, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := polynomial_rings_eq_lem_5442
  obtain ⟨hT, -, -⟩ := hsl'
  have h_step_hyp_26890 := hps
  obtain ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, -, -, -, -⟩ := h_step_hyp_26890
  have h_step_hyp_30618 := polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨he, -, h_step_hyp_57348, -, -⟩ := h_step_hyp_30618
  obtain ⟨hb, -⟩ := matrix_linear_le_of_det_lem_2 v ok
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by linarith
  refine ⟨matrix_linear_prop_of_matrix_lem_78 R v h_eq_hyp_5822 (by omega) hps polynomial_rings_eq_lem_5442 h_step_hyp_46502 hgd,
    matrix_linear_prop_of_matrix_lem_78 R v ok (by omega) ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560, polynomial_rings_eq_of_mvpoly_poly_lem_560, he, rfl, fun a => ?_⟩ polynomial_rings_eq_lem_5442 hbe ?_, ?_⟩
  · exact (h_step_hyp_57348 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show ConvexMeasureSitesNs v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← matrix_linear_eq_of_submodule_lem_74 R he hT j y]
    exact MatrixLinearNs2280.suppCoeffDef (hπ j) hy polynomial_rings_eq_lem_496 hs
  · intro a ha hz
    exact matrix_linear_eq_lem_5552 v (matrix_linear_prop_lem_748 R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end PureShimura.CoreArithmeticNs2568
