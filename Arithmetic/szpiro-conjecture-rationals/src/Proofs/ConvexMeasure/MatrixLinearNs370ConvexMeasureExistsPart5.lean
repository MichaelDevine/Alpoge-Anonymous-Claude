module

public import Proofs.ConvexMeasure.MatrixLinearNs370Defect
public import Proofs.ConvexMeasure.MatrixLinearNs370Approx
import Proofs.ConvexMeasure.MatrixLinearNs370LiftConvexMeasureEq
import Proofs.TensorLiouville.MatrixLinearNs370SumsSum146

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {a₂ : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_exists_lem_210 (O : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) {ι : Type} (𝒢 : ι → ConvexMeasureNs34 O.a)
    (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) :
    ∃ (O₁ h_step_hyp_54108 : ConvexMeasureNs4 K (MatrixLinearNs2728 p)) (d : ConvexMeasureNs552 O.a O₁.a) (j : ConvexMeasureNs142 h_step_hyp_54108.a O₁.a) (h_step_hyp_54960 : ι → ConvexMeasureNs34 h_step_hyp_54108.a),
      ConvexMeasureCentralNs h_step_hyp_54108.a ∧ ∀ i, d.CoreArithmeticNs3616 (𝒢 i) ((h_step_hyp_54960 i).convexMeasureDef_358 j) := by
  obtain ⟨O₁, d, polynomial_rings_prop_lem_2038, min⟩ := tensor_liouville_exists_lem_42 O (fun i => (𝒢 i).f 0) (fun i => (𝒢 i).h 0) fun i => (𝒢 i).matrix_linear_eq_lem_3368
  let h_step_hyp_5130 : ι → ConvexMeasureNs34 O₁.a := fun i => (𝒢 i).map d (polynomial_rings_prop_lem_2038 i)
  have h₁ : ∀ i k, ConvexMeasureNs92 (h_step_hyp_5130 i) (h_step_hyp_5130 k) := fun i k =>
    ((convex_measure_eq_lem_5780 d (polynomial_rings_prop_lem_2038 i)).convex_measure_eq_lem_100 (convex_measure_eq_lem_5780 d (polynomial_rings_prop_lem_2038 k)) (h i k)).1
  obtain ⟨h_step_hyp_54108, j, h_step_hyp_54960, eqv, cl, gen⟩ := abs_exists_lem_152 O₁ h_step_hyp_5130
  refine ⟨O₁, h_step_hyp_54108, d, j, h_step_hyp_54960, fun u hu => ?_, eqv⟩
  have fix : ∀ g, O₁.a.convexMeasureDef_370 g (j.convexMeasureDef_370 u) = j.convexMeasureDef_370 u := fun g => by rw [← j.convex_measure_eq_lem_6662, hu]
  obtain ⟨O₂, c, V', matrixLinearDef_1292, -⟩ := convex_measure_exists_lem_358 O₁ (j.convexMeasureDef_370 u) fix
  have statement_type_bridge := min O₂ c fun i => (convex_measure_prop_lem_1612 matrixLinearDef_1292 (polynomial_rings_prop_lem_2038 i) fun t =>
    convex_measure_prop_lem_1316 (fun k => h₁ k i) (cl (u.step t)) fun g => congrArg (FilteredRingGrading.step · t) (fix g)).1
  let 𝒰 : Set (h_step_hyp_54108.M.Sub Unit) := {S | j.hom.app Unit S ∈ Set.range (d.matrixLinearDef_1292 Unit)}
  have top : ⊤ ∈ 𝒰 := ⟨⊤, (d.convex_measure_eq_lem_4392 Unit).trans j.hom.matrix_linear_eq_lem_13016.symm⟩
  have matrix_linear_eq_zero_lem_1600 : ∀ κ [Fintype κ], h_step_hyp_54108.M.ConvexMeasureGenNs 𝒰 κ = Set.univ := fun κ _ => by
    refine Set.eq_univ_of_univ_subset ((gen κ).ge.trans (ConvexMeasureNs826.matrix_linear_subset_lem_88 ?_))
    rintro S ⟨i, t, ⟨v, -, e⟩ | ⟨φ, -, e⟩⟩
    exacts [⟨_, e.symm⟩, ⟨_, e.symm⟩]
  obtain ⟨φ, hφ⟩ := tensor_liouville_eq_of_matrix_lem_18 (j.core_arithmetic_le_of_poly_lem_2.trans c).toConvexMeasureNs2184 top matrix_linear_eq_zero_lem_1600 fun m n t A hA => by
    choose B hB using hA
    have e := congrFun statement_type_bridge ⟨m, n, t, B⟩
    simp only [IsMatrixEqPred66, ConvexMeasureNs552.trans, OrderHom.comp_coe, Function.comp_apply, hB] at e
    rw [← j.matrixLinearDef_900, ConvexMeasureNs826.convex_measure_eq_lem_2530]
    simp only [CoreArithmeticNs170.Hom.matrix_linear_mem_lem_858]
    exact e
  have matrixLinearDef_900 : ∀ κ [Fintype κ] (A : h_step_hyp_54108.M.Sub κ), ConvexMeasureNs826.matrixLinearDef_900 (M := O₂.M) (φ.app κ A) = ConvexMeasureNs826.matrixLinearDef_900 A :=
    fun κ _ A => by rw [hφ, ConvexMeasureNs826.ConvexMeasureNs2184.matrix_linear_eq_lem_8036]
  have convexMeasureDef_370 : ∀ x, ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (matrixLinearDef_900 Unit) x = c.convexMeasureDef_370 (j.convexMeasureDef_370 x) := fun x => FilteredRingGrading.ext (funext fun t => hφ Unit _)
  exact ⟨O₂.M, φ, matrixLinearDef_900, V', convexMeasureDef_370 u ▸ matrixLinearDef_1292.matrix_linear_eq_lem_3368, fun x => convexMeasureDef_370 u ▸ convexMeasureDef_370 x ▸ matrixLinearDef_1292.polynomial_rings_prop_lem_2038 _⟩
set_option linter.unusedVariables false in
theorem TensorLiouvilleUltraNs.convex_measure_le_lem_1930 (hM : M.mass_2 = 1) (hc : ConvexMeasureCentralNs a) {X : ConvexMeasureNs34 a} {ε ε' : ℝ} (Φ : TensorLiouvilleUltraNs X ε) (hΦ : Φ.CoreArithmeticNs50 ε)
    (Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε') : tensorLiouvilleDef_126 Φ.matrixLinearDef_486 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486) ≤ ε * norm_integral_eq_of_measurable_lem Ψ.matrixLinearDef_486 := by
  have hw := Ψ.convex_measure_eq_lem_6994
  refine (convex_measure_le_lem_4226 hw Φ.convex_measure_exists_lem_472).trans ((Φ.convex_measure_le_lem_2528 hc hΦ (convex_measure_eq_lem_758 hw)).trans ?_)
  exact mul_le_mul_of_nonneg_left ((convex_measure_eq_lem_2584 hw).convex_measure_eventually_lem_68.trans_eq (convex_measure_eq_lem_3402 _ _ _))
    ((abs_nonneg _).trans Φ.norm)

end PlacedTensorLiouville.MatrixLinearNs370
