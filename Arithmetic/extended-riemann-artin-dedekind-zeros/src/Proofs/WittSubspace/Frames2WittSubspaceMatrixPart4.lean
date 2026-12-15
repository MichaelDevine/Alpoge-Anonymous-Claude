module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs1136

variable {p : ℕ} [Fact p.Prime] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

theorem witt_subspace_prop_of_matrix_det_lem_4 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittSubspaceNs46 p)} {g : Matrix B B (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hg : IsUnit g.det) : IsFrame (L * g) := by
  set r : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold IsFrame
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem witt_subspace_eq_lem_2816 (x : W.M.F) : artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M) x = x := FilteredRingGrading.ext (funext fun _ => rfl)

theorem matrix_linear_eq_lem_544 {φ ψ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) (hψ : ConvexMeasureNs826.ConvexMeasureNs748 ψ) (x : W.M.F) :
    artin_galois_eq_lem_1890 (hφ.comp hψ) x = artin_galois_eq_lem_1890 hψ (artin_galois_eq_lem_1890 hφ x) := FilteredRingGrading.ext (funext fun _ => rfl)

theorem witt_subspace_eq_lem_3474 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : MatrixLinearExpansionNs x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem convex_measure_eq_lem_3854 {x y z : W.M.F} {c c' : ℝ} (h : MatrixLinearExpansionNs x y c) (h' : MatrixLinearExpansionNs y z c') : MatrixLinearExpansionNs x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem convex_measure_eq_lem_1628 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B] :
    ConvexMeasureNs1152 ξ (1 : Matrix B B (WittSubspaceNs46 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 _ => ⟨Z, IsConvexMeasureExistsPred82, fun ε hε => ?_⟩⟩
  refine ⟨CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 _, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M, ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 W.M, fun y => by rw [witt_subspace_eq_lem_2816, witt_subspace_eq_lem_2816],
    fun i => ?_⟩
  rw [witt_subspace_eq_lem_2816, Matrix.mul_one]
  exact witt_subspace_eq_lem_3474 _ hε.le

theorem polynomial_rings_prop_lem_1096 (ξ : MatrixZmodStruct10 W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (WittSubspaceNs46 p)}
    (hg : ConvexMeasureNs1152 ξ g) (hh : ConvexMeasureNs1152 ξ h) : ConvexMeasureNs1152 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ?_⟩
  obtain ⟨h_mvpoly_poly_hyp_118, h_ideal_hyp_78, combinatorics_graph_mem_lem_360⟩ := hh.2 Z (fun i => L i * g) a IsConvexMeasureExistsPred82 (fun i => witt_subspace_prop_of_matrix_det_lem_4 (hL i) hg.1)
  obtain ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, matrix_linear_eq_lem_8260⟩ := hg.2 h_mvpoly_poly_hyp_118 L a h_ideal_hyp_78 hL
  refine ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, fun ε hε => ?_⟩
  obtain ⟨h_step_hyp_1620, h_step_hyp_47646, h_step_hyp_21084, h_step_hyp_6800, h_step_hyp_33504, h_step_hyp_48484⟩ := combinatorics_graph_mem_lem_360 (ε / 2) (half_pos hε)
  obtain ⟨h_step_hyp_9406, h_step_hyp_24138, h_step_hyp_30718, h_step_hyp_50150, h_step_hyp_20294, h_step_hyp_41576⟩ := matrix_linear_eq_lem_8260 (ε / 2) (half_pos hε)
  refine ⟨h_step_hyp_1620.comp h_step_hyp_9406, h_step_hyp_24138.comp h_step_hyp_47646, h_step_hyp_30718.comp h_step_hyp_21084, h_step_hyp_6800.comp h_step_hyp_50150, fun y => ?_, fun i => ?_⟩
  · rw [matrix_linear_eq_lem_544 h_step_hyp_6800 h_step_hyp_50150, matrix_linear_eq_lem_544 h_step_hyp_30718 h_step_hyp_21084, h_step_hyp_20294, h_step_hyp_33504]
  · have step := convex_measure_eq_lem_3854 ((MatrixLinearNs1650.convex_measure_iff_lem_46 h_step_hyp_21084).2 (h_step_hyp_41576 i)) (h_step_hyp_48484 i)
    rw [add_halves, ← matrix_linear_eq_lem_544 h_step_hyp_30718 h_step_hyp_21084, Matrix.mul_assoc] at step
    exact step

end WittSubspaceNs1136

theorem witt_subspace_eq_lem_3064 : WittSubspaceNs1136 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨WittSubspaceNs1136.convex_measure_eq_lem_1628 ξ, fun _ _ hg hh => WittSubspaceNs1136.polynomial_rings_prop_lem_1096 ξ hg hh⟩

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
