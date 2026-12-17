import Proofs.Derivation.DerivationMvpolyMatrix23
import Proofs.Matrix.MatrixDetComplex22

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_7646

theorem aux_lem_5280 : matrixComplexAnalyticDef_2 → derivationMatrixDetDef_19 := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o aux_sym_1240 aux_sym_4870 h
  obtain ⟨aux_sym_3954, hP⟩ := hW.2 U Φ V o aux_sym_1240 fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have aux_sym_1771 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((aux_sym_3954.continuousAt (o.mem_nhds m)).mul ((aux_sym_4870 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (aux_sym_1771 y m).continuousWithinAt,
    fun y m => ⟨_, (aux_sym_1771 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, aux_sym_10146⟩ := aux_sym_4033.AuxNs2556.aux_sym_5150 (V := fun _ : AuxStruct22 p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (aux_sym_10146.and (o.mem_nhds m)))
  refine ⟨r, aux_sym_6612, c', c1, fun z hz ψ hψ aux_sym_4537 M hM => ?_⟩
  obtain ⟨s1, s2, aux_sym_7098⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact aux_sym_4033.AuxNs2556.aux_decl_213 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (aux_sym_4870 z aux_sym_7098) (h z aux_sym_7098).1 a1 a2 a3 aux_sym_4537

end aux_sym_7646
