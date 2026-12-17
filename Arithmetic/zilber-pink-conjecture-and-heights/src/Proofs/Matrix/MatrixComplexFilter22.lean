import Proofs.Matrix.MatrixDetComplexLe18
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixSubmoduleLinIndep17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.H
open Matrix Complex Filter Topology
open W (aux_sym_2804 aux_sym_1372 aux_sym_816 matrixDef_334 AuxNs5263 aux_sym_4831)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364 auxDef_10560 aux_sym_4497 aux_sym_5701 aux_sym_9538)
open N (AuxNs120 complexDef_122)
open N.MatrixDetNs5 (aux_sym_5904 aux_sym_9621 subalgebraComplexAnalyticDef_2 complex_analytic_iff_lem_4)
open aux_sym_10665.Y (aux_sym_489 aux_lem_340 aux_sym_8472 aux_lem_30529 aux_lem_12298 of_complex_lem_42 norm_eq_of_complex_lem_15 aux_eq_lem_1009 mem_of_subalgebra_complex_lem_2 aux_eq_lem_5899 complex_analytic_of_eventually_lem_3 aux_sym_9676)
open aux_sym_10665.P (aux_sym_8275 aux_eq_lem_10405 aux_sym_4150)
open U
open scoped N.aux_sym_10325
open aux_sym_10665.P (aux_decl_406 aux_sym_92 E aux_lem_6142 aux_lem_23687 aux_lem_28124 aux_lem_21281)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.AuxNs3719} {c : aux_sym_3583 a.m ℝ}
omit hy
theorem aux_lem_10301 : AuxNs1198 := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [aux_eq_lem_9594] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_step_5294 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := mem_of_complex_lem_5 hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (aux_sym_9156 hy (aux_le_lem_8275 j) _ (by simpa using k)).elim fun _ t => aux_ne_zero_lem_104 hy t) fun k => by
        rw [← norm_ne_zero_iff, det_norm_eq_of_complex_lem_2 hy, G, eq_of_complex_lem_381, aux_eq_lem_2294, show (I * (2 * ζ.im : ℝ)) • aux_sym_135 (aux_sym_3459 (a.N j)) =
          (2 * I) • aux_sym_135 (ζ.im • aux_sym_3459 (a.N j)) from funext fun i => by simp only [aux_sym_135, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (aux_lt_lem_1105 hy).ne' (norm_ne_zero_iff.2 (det_ne_zero_lem_13 hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((aux_sym_1771 hy).aux_sym_4426 (aux_sym_3459 (a.N j))))
        rw [N.A.aux_eq_lem_14344]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => aux_lem_340 (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => aux_sym_489 y (G a (Pi.single j 1) z), fun t => ‖aux_sym_5771 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / aux_decl_156 D y,
    (aux_lem_7330 hy j).atTop_div_const (aux_lt_lem_1105 hy), ?_, fun f hf z m => (complex_analytic_lem_40 hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(aux_lem_22086 a j z).subst (motive := fun g => complexDef_122 D g y _) (T' z m), by
      rw [← aux_lem_22086, aux_sym_10146 hy (T' z m), div_mul_cancel₀ _ (aux_lt_lem_1105 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_step_52365 : δ ≤ 1 := by nlinarith
  have k := norm_le_of_complex_lem_155 hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have aux_sym_5336 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have aux_sym_5555 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at aux_sym_5336
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_eq_lem_141] at k
  refine (le_div_iff₀ (aux_lt_lem_1105 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (aux_lt_lem_1105 hy).le) k)
  push_cast
  nlinarith⟩
end aux_sym_6671.aux_sym_10278.H
