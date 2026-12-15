import Proofs.CoreArithmetic.CoreArithmeticNs2430WittSubspaceNs796

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs656

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem coeff_eq_of_matrix_lem_6 (t : WittSubspaceNs46 p) (w : Matrix Bool A (WittSubspaceNs46 p)) (α : Bool) (l : A) :
    (matrixMatrixDef_24 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrixMatrixDef_24, matrixMatrixDef_234, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem witt_subspace_prop_of_matrix_lem_24 (t : WittSubspaceNs46 p) {w : Matrix Bool A (WittSubspaceNs46 p)} (hw : IsFrame w) :
    IsFrame (matrixMatrixDef_24 t w) := by
  unfold IsFrame at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeff_eq_of_matrix_lem_6] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem witt_subspace_prop_of_prime_zmod_lem {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittSubspaceNs46 p) - (b : WittSubspaceNs46 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p) (a : ZMod p) = algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective e'

end WittSubspaceNs656

open WittSubspaceNs656

theorem sum_zmod_le_lem_6 : WittSubspaceNs656 := by
  intro h_step_hyp_16184 h_eq_hyp_4872 h_step_hyp_47220 h_step_hyp_59878 h_step_hyp_17512 p _ _ W n ζ ξ κ _ _ _ _ h_step_hyp_46990 val_fld_4704 A _ _ Z w j k N c s IsConvexMeasureExistsPred82 hw hinj hunit
    hc0 hc1 hcle
  show dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))
      (coeffDef_52 s)) ((∑ v, c v) • ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j)) ≤ √(2 * κ)
  have hframe : ∀ t : WittSubspaceNs46 p, IsFrame (matrixMatrixDef_24 t w) := fun t => witt_subspace_prop_of_matrix_lem_24 t hw
  have h_step_hyp_16176 : ∀ v, norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j)) =
      norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j)) := by
    intro v
    have h1 := (h_eq_hyp_4872 p W n ζ ξ κ h_step_hyp_46990 Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) j IsConvexMeasureExistsPred82 (hframe _)).1
    have h2 := (h_eq_hyp_4872 p W n ζ ξ κ h_step_hyp_46990 Z (matrixMatrixDef_24 s w) j IsConvexMeasureExistsPred82 (hframe s)).1
    exact (pow_left_inj₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, coreArithmeticDef_2204⟩ := h_eq_hyp_4872 p W n ζ ξ κ h_step_hyp_46990 Z (matrixMatrixDef_24 s w) j IsConvexMeasureExistsPred82 (hframe s)
  have coeff_ne_zero_of_val_lem : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_step_hyp_18170 := h_step_hyp_16184 p W n ζ ξ κ h_step_hyp_46990 Z w j (N 0) (N 1) s IsConvexMeasureExistsPred82 hw (witt_subspace_prop_of_prime_zmod_lem coeff_ne_zero_of_val_lem)
  have h_eq_hyp_418 := h_step_hyp_17512 p W k N (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j)) s hinj
  simp only [hc0, hc1, one_smul, h_step_hyp_18170, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_16176] at h_eq_hyp_418
  rw [← Finset.sum_mul] at h_eq_hyp_418
  have h_mem_hyp_2010 := h_step_hyp_59878 p W n ζ ξ κ h_step_hyp_46990 val_fld_4704 Z w j (k + 2) N c s IsConvexMeasureExistsPred82 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_sum_mem_hyp_98 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_sum_mem_hyp_98] at h_mem_hyp_2010
  rw [hsum]
  exact h_step_hyp_47220 p W _ _ _ _ κ h_mem_hyp_2010 (by exact_mod_cast h_eq_hyp_418) g2 coreArithmeticDef_2204

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
