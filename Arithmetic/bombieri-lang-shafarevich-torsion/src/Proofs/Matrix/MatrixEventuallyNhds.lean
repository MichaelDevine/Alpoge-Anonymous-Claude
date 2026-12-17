import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.Matrix.MatrixDetComplex22

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace aux_sym_4033

theorem aux_lem_5280 : aux_sym_5167.AuxNs5459.matrixComplexAnalyticDef_2 → derivationMatrixDetDef_19 := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o aux_sym_1240 aux_sym_4870 aux_sym_3048 h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (aux_sym_1240 a y m).continuousAt
  have aux_sym_1771 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((aux_sym_4870 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (aux_sym_1771 y m).continuousWithinAt,
    fun y m => ⟨_, (aux_sym_1771 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, aux_sym_10146⟩ := AuxNs2556.aux_sym_5150 (aux_sym_3048.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have aux_sym_10046 : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, aux_sym_6612, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (aux_sym_10146.and aux_sym_10046))
  refine ⟨r, aux_sym_6612, c', c1, fun z hz ψ hψ aux_sym_4537 M hM => ?_⟩
  obtain ⟨s1, s2, aux_sym_7098⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    AuxNs2556.aux_sym_1508 (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (aux_sym_1240 a z aux_sym_7098) ((h z aux_sym_7098).2.2 a) (M j)
  exact AuxNs2556.aux_decl_213 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (aux_sym_4870 z aux_sym_7098) (h z aux_sym_7098).1 a1 a2 a3 aux_sym_4537

end aux_sym_4033
