module

public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (MatrixLinearExpansionNs convexMeasureDef_274 ConvexMeasureCellNs8)

namespace WittSubspaceNs888

variable {p : ℕ} [Fact p.Prime]

def wittTeichmullerMatrixDef {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : Matrix σ σ (WittSubspaceNs46 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p) else 1

theorem witt_subspace_eq_lem_76 {σ : Type} [DecidableEq σ] (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef ∅ t = 1 := by
  simp [wittTeichmullerMatrixDef]

theorem witt_teichmuller_matrix_eq_lem {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    wittTeichmullerMatrixDef Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : MatrixLinearNs370.AlgClosureLoc6 p) := by
  simp [wittTeichmullerMatrixDef]

theorem witt_subspace_eq_lem_1318 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : wittTeichmullerMatrixDef (insert β s) t = wittTeichmullerMatrixDef_2 β (t β) (wittTeichmullerMatrixDef s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, hβ]
    · simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, Matrix.diagonal_apply_ne _ hα]
  · simp [wittTeichmullerMatrixDef, wittTeichmullerMatrixDef_2, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem witt_subspace_prop_lem_106 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    IsFrame (wittTeichmullerMatrixDef s t) := by
  let u : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (wittTeichmullerMatrixDef s t α l).coeff 0) = u • fun α => Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [wittTeichmullerMatrixDef, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [wittTeichmullerMatrixDef, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun (MatrixLinearNs370.AlgClosureLoc6 p) σ).linearIndependent.units_smul u

theorem witt_subspace_eq_lem_2438 (lim : CoreArithmeticNs2248) {M : ConvexMeasureNs826.{0} (MatrixLinearNs370.AlgClosureLoc6 p)} (N : ConvexMeasureCellNs8 M) {y z : M.F} (hy : N.WittSubspacePointsNs4 y)
    (s : ℕ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) (h : IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => convexMeasureDef_274 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => PlacedTensorLiouville.MatrixLinearNs1650.convex_measure_eq_lem_7458 fun a => ConvexMeasureCellNs8.convex_measure_iff_lem_206 (hy a) _
  rw [fix] at h
  have const : IsPrimeEventuallyPred8 p (fun _ => y) y := ⟨0, .of_forall fun _ => MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end WittSubspaceNs888

open WittSubspaceNs888 in
theorem witt_subspace_eq_lem_1472 : WittSubspaceNs888 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (wittTeichmullerMatrixDef s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [witt_subspace_eq_lem_76]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_witt_le_hyp, h_step_hyp_50694⟩ := hR.convexMeasureDef_208 E β hE
      have h := h_step_hyp_50694 (wittTeichmullerMatrixDef s t) a (t β) (witt_subspace_prop_lem_106 s t)
      beta_reduce at h h_witt_le_hyp
      rw [ih, ← witt_subspace_eq_lem_1318 hβ] at h
      exact witt_subspace_eq_lem_2438 lim N (h_witt_le_hyp a) _ h
  simpa [witt_teichmuller_matrix_eq_lem] using key Finset.univ

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
