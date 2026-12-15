import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs862

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def matrixPrimeSumDef_2 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem sum_zmod_eq_lem_2 (Z X : towerBound → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    zmodZmodDef_158 Z X z = fun α ω => ∑ β, ((matrixPrimeSumDef_2 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * zmodZmodDef_158 Z X 0 β ω := by
  funext α ω
  cases α <;> simp [zmodZmodDef_158, matrixPrimeSumDef_2]
  ring

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_zmod_lem_22 {Z X : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun ω b => zmodZmodDef_158 Z X 0 b ω) (z : ZMod (p ^ n)) :
    MatrixLinearNs1134 fun ω b => zmodZmodDef_158 Z X z b ω :=
  h.convex_measure_eq_lem_3554 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, zmodZmodDef_158, zero_mul, add_zero, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem core_arithmetic_prop_of_matrix_coeff_lem {w : Matrix Unit Bool (WittSubspaceNs46 p)} (h : (w () false).coeff 0 ≠ 0) : IsFrame w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem witt_subspace_eq_lem_660 (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) :=
  core_arithmetic_prop_of_matrix_coeff_lem (by simp [matrixZmodDef_6])

omit [NeZero p] in
theorem witt_subspace_eq_lem_454 (r : ℤ) (s : WittSubspaceNs46 p) :
    matrixZmodDef_6 s * (matrixPrimeSumDef_2 r).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixZmodDef_6 ((r : WittSubspaceNs46 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, matrixZmodDef_6, matrixPrimeSumDef_2]
  ring

end WittSubspaceNs862

open WittSubspaceNs862 in
theorem witt_subspace_eq_lem_2060 : WittSubspaceNs862 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have h_eq_hyp_4974 := witt_subspace_eq_of_zmod_lem_22 hU z
  have pull : ∀ s, ξ (zmodZmodDef_158 Z X z) (matrixZmodDef_6 s) a = ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + s)) a := by
    intro s
    have e := hF.pull (zmodZmodDef_158 Z X 0) (matrixPrimeSumDef_2 (z.val : ℤ)) (matrixZmodDef_6 s) a hU
      (by rw [sum_zmod_eq_lem_2 Z X z] at h_eq_hyp_4974; exact h_eq_hyp_4974) (witt_subspace_eq_lem_660 s)
    rw [← sum_zmod_eq_lem_2, witt_subspace_eq_lem_454] at e
    simpa using e
  have hframe : IsFrame (wittTeichmullerMatrixDef_2 false t (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p)))) :=
    core_arithmetic_prop_of_matrix_coeff_lem (by simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6])
  have e1 : ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 y) a = ξ (zmodZmodDef_158 Z X z) (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (zmodZmodDef_158 Z X 0) (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + WittVector.teichmuller p ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) *
      (y - (z.val : WittSubspaceNs46 p)))) a = ξ (zmodZmodDef_158 Z X z) (wittTeichmullerMatrixDef_2 false t (matrixZmodDef_6 (y - (z.val : WittSubspaceNs46 p)))) a := by
    rw [← pull, ← hF.unit (zmodZmodDef_158 Z X z) _ a (fun _ => WittVector.teichmuller p ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p)) h_eq_hyp_4974 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6, ← mul_assoc, ← map_mul]
    · simp [wittTeichmullerMatrixDef_2, matrixZmodDef_6]
  have h := (hL z).2 _ a t (witt_subspace_eq_lem_660 (y - (z.val : WittSubspaceNs46 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
