module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs986

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_det_lem {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (WittSubspaceNs46 p))
    (hM : IsUnit M.det) : IsFrame M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem core_arithmetic_le_lem_3692 (h_ne_zero_hyp_354 : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} {x y : M.F}
    (h : ∀ ε > 0, MatrixLinearExpansionNs x y ε) : x = y := by
  have hx : IsPrimeEventuallyPred8 p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using MatrixLinearNs1650.MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 x le_rfl⟩
  have hy : IsPrimeEventuallyPred8 p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (h_ne_zero_hyp_354 p M (fun _ => x)).2.1 x y hx hy

end WittSubspaceNs986

open WittSubspaceNs986 in
theorem witt_subspace_eq_lem_1624 : WittSubspaceNs986 := by
  intro h_ne_zero_hyp_354 p _ _ W n ζ ξ κ _ _ _ h_eq_hyp_6812 hT σ _ _ M a hM hbase A _ _ Z w IsConvexMeasureExistsPred82 hw
  obtain ⟨E, hE, h_step_hyp_47996⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) IsConvexMeasureExistsPred82 hw
    (fun b => by cases b
                 · exact witt_subspace_prop_of_matrix_det_lem 1 (by simp)
                 · exact witt_subspace_prop_of_matrix_det_lem M hM)
  have statement_type_bridge : ξ E M a = ξ E 1 a := (hbase E hE).trans (h_eq_hyp_6812.base E a hE).symm
  refine core_arithmetic_le_lem_3692 h_ne_zero_hyp_354 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := h_step_hyp_47996 (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [statement_type_bridge] at top
  simpa using (top.symm.trans bot)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
