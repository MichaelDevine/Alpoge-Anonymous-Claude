module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart57

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

namespace WittSubspaceNs204

variable {p : ℕ} [Fact p.Prime]

theorem witt_teichmuller_matrix_prop_lem_2 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem witt_teichmuller_matrix_eq_lem_2 {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ)
    (w : Matrix σ A (WittSubspaceNs46 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) = wittTeichmullerMatrixDef_2 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, wittTeichmullerMatrixDef_2, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem witt_subspace_exists_lem_10 {W : MatrixLinearNs370.primeZmodDef_40 p} (u : (PlacedTensorLiouville.MatrixLinearNs1650.TensorLiouvilleTellNs W.M)ˣ) :
    ∃ (Φ : W.M.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hΦ : ConvexMeasureNs826.ConvexMeasureNs748 Φ), ∀ x, artin_galois_eq_lem_1890 hΦ x = PlacedTensorLiouville.MatrixLinearNs1650.convexMeasureDef_274 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := ConvexMeasureNs826.convex_measure_eq_lem_2804 u
  exact ⟨Φ, hΦ, fun x => FilteredRingGrading.ext (funext fun s => by rw [PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_3580, PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_5926, app])⟩

theorem prime_le_lem_94 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end WittSubspaceNs204

open WittSubspaceNs204 in
theorem witt_subspace_eq_lem_3524 : WittSubspaceNs204 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨witt_teichmuller_matrix_prop_lem_2 l t, fun Z I τ _ _ L a IsConvexMeasureExistsPred82 hL => ⟨Z, IsConvexMeasureExistsPred82, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, artin_galois_le_lem_2912⟩ := rule.convexMeasureDef_208 Z l IsConvexMeasureExistsPred82
  choose c hc using fun i => artin_galois_le_lem_2912 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => prime_le_lem_94 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, h_diff_hyp_60⟩ := witt_subspace_exists_lem_10 (N.tor p D (wittSubspaceDef_788 D t))
  obtain ⟨Ψ, hΨ, h_step_hyp_34498⟩ := witt_subspace_exists_lem_10 (N.tor p D (wittSubspaceDef_788 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [h_step_hyp_34498, h_diff_hyp_60, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [h_diff_hyp_60, witt_teichmuller_matrix_eq_lem_2]
    exact (hD.1 i).mono (hD.2 i)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
