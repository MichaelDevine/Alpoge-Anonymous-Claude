module

public import Proofs.ConvexMeasure.MatrixLinearNs370DefectPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LiftConvexMeasureEqPart2
import Proofs.TensorLiouville.MatrixLinearNs370SumsSum146Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_exists_lem_210 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) {ι : Type} (𝒢 : ι → ConvexMeasureNs34 O.a)
    (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_step_hyp_54108 : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O₁.a) (j : ConvexMeasureNs142 h_step_hyp_54108.a O₁.a) (h_step_hyp_54960 : ι → ConvexMeasureNs34 h_step_hyp_54108.a),
      ConvexMeasureCentralNs h_step_hyp_54108.a ∧ ∀ i, d.CoreArithmeticNs3616 (𝒢 i) ((h_step_hyp_54960 i).convexMeasureDef_358 j) := by
  obtain ⟨O₁, d, hd, artin_galois_exists_of_submodule_matrix_lem⟩ := tensor_liouville_exists_lem_42 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0)
    fun i => (𝒢 i).matrix_linear_eq_lem_3368
  let h_step_hyp_5130 := fun i => (𝒢 i).map d (hd i)
  obtain ⟨h_step_hyp_54108, j, h_step_hyp_54960, heqv, polynomial_rings_eq_lem_148, hgen⟩ := abs_exists_lem_152 O₁ h_step_hyp_5130
  refine ⟨O₁, h_step_hyp_54108, d, j, h_step_hyp_54960, fun u hu => ?_, heqv⟩
  have hc k i : ConvexMeasureNs92 (h_step_hyp_5130 k) (h_step_hyp_5130 i) := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h k i
    exact ⟨(convex_measure_eq_lem_402 _ (hd i) h₁).1, (convex_measure_eq_lem_402 _ (hd i) h₂).1, (convex_measure_eq_lem_402 _ (hd i) h₃).1,
      (convex_measure_eq_lem_402 _ (hd i) h₄).1⟩
  have hV : ∀ g, O₁.a.convexMeasureDef_370 g (j.convexMeasureDef_370 u) = j.convexMeasureDef_370 u := fun g => by rw [← j.convex_measure_eq_lem_6662, hu]
  obtain ⟨O', c, V', matrix_linear_ne_zero_lem_686, -⟩ := convex_measure_exists_lem_358 O₁ (j.convexMeasureDef_370 u) hV
  have h_eventually_hyp_196 := artin_galois_exists_of_submodule_matrix_lem O' c fun i => (convex_measure_prop_lem_1612 matrix_linear_ne_zero_lem_686 (hd i) fun t => convex_measure_prop_lem_1316
    (fun k => hc k i) (polynomial_rings_eq_lem_148 (u.step t)) fun g => congrArg (FilteredRingGrading.step · t) (hV g)).1
  obtain ⟨φ, hφ⟩ := tensor_liouville_eq_of_matrix_lem_18 (j.core_arithmetic_le_of_poly_lem_2.trans c).toConvexMeasureNs2184
    (𝒰 := {S | ∃ B, d.matrixLinearDef_1292 Unit B = j.hom.app Unit S}) ⟨⊤, by rw [d.convex_measure_eq_lem_4392, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016]⟩
    (fun κ _ => Set.eq_univ_of_univ_subset ((hgen κ).ge.trans (ConvexMeasureNs826.matrix_linear_subset_lem_88
      (by rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩ <;> exact ⟨_, e.symm⟩))))
    fun m n t A hA => by
      choose B hB using hA
      have e : ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => c.matrixLinearDef_1292 Unit (d.matrixLinearDef_1292 Unit (B i))) =
        ConvexMeasureNs826.matrixLinearDef_900 (sumDef_146 t fun i => d.matrixLinearDef_1292 Unit (B i)) := congrFun h_eventually_hyp_196 ⟨m, n, t, B⟩
      simp only [hB] at e
      refine e.trans ?_
      rw [← j.matrixLinearDef_900, sumDef_146, ConvexMeasureNs826.ConvexMeasureNs748.matrix_linear_eq_lem_13568 j.matrixLinearDef_900]
      simp only [CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858]
  have hl : ConvexMeasureNs826.ConvexMeasureNs748 φ := fun ι _ A => by rw [hφ]; exact (j.core_arithmetic_le_of_poly_lem_2.trans c).matrix_linear_eq_lem_8036 ι A
  have e x : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hl Unit) x = c.convexMeasureDef_370 (j.convexMeasureDef_370 x) := FilteredRingGrading.ext (funext fun _ => hφ Unit _)
  refine ⟨O'.M, φ, hl, V', ?_, fun x => ?_⟩ <;> simp only [e]
  exacts [matrix_linear_ne_zero_lem_686.matrix_linear_eq_lem_3368, matrix_linear_ne_zero_lem_686.polynomial_rings_prop_lem_2038 _]

set_option linter.unusedVariables false in
theorem TensorLiouvilleUltraNs.convex_measure_le_lem_1930 (hM : M.mass_2 = 1) (hc : ConvexMeasureCentralNs a) {X : ConvexMeasureNs34 a} {ε ε' : ℝ} (Φ : TensorLiouvilleUltraNs X ε)
    (hΦ : Φ.CoreArithmeticNs50 ε) (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε') :
    tensorLiouvilleDef_126 Φ.matrixLinearDef_486 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486) ≤ ε * norm_integral_eq_of_measurable_lem Ψ.matrixLinearDef_486 := by
  have hw := Ψ.convex_measure_eq_lem_6994
  calc tensorLiouvilleDef_126 Φ.matrixLinearDef_486 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486)
      ≤ tensorLiouvilleDef_126 Φ.matrixLinearDef_486 (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) Ψ.matrixLinearDef_486) := convex_measure_le_lem_4226 hw Φ.convex_measure_exists_lem_472
    _ ≤ ε * norm_integral_eq_of_measurable_lem (ArtinGaloisStruct2 fun n => a.convexMeasureDef_370 (primeDef_232 p 0 n) Ψ.matrixLinearDef_486) :=
        Φ.convex_measure_le_lem_2528 hc hΦ (convex_measure_eq_lem_758 hw)
    _ ≤ ε * norm_integral_eq_of_measurable_lem Ψ.matrixLinearDef_486 :=
        mul_le_mul_of_nonneg_left ((convex_measure_eq_lem_2584 hw).convex_measure_eventually_lem_68.trans (convex_measure_eq_lem_3402 _ _ _).le)
          ((abs_nonneg _).trans Φ.norm)

end PlacedTensorLiouville.MatrixLinearNs370
