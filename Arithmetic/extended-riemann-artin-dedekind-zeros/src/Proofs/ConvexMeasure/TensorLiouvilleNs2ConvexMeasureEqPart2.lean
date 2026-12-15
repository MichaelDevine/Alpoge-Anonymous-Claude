module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubsetPart2
public import Proofs.TensorLiouville.TensorLiouvilleNs2TensorLiouvilleLtPart2

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

variable {F F' : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := if_pos le_rfl

theorem exp_eq_lem_78 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : combinatoricsGraphDef_620 I x ^ 2 = ConvexMeasureNs406.integralDef_18 I x x :=
  Real.sq_sqrt (convex_measure_le_lem_1726 I x)

theorem convex_measure_prop_of_exp_lem_22 (h : CombinatoricsGraphNs448 F r) (hx : CombinatoricsGraphNs406 I x)
    (one : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⟨IsCombinatoricsGraphLePred62 x y, 0⟩ = Real.exp (y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.IsCardExistsPred (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (fun o : Bool => if o then ⟨IsCombinatoricsGraphLePred62 x y, β⟩ else ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) = expIntegralDef (y * combinatoricsGraphDef_620 I x) β 0) :
    TendstoTendstoExpStruct F I x := by
  refine ⟨fun y hy => ?_, fun y hy β => ?_⟩
  · rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun _ : Unit => ⟨IsCombinatoricsGraphLePred62 x y, 0⟩) 1
      (fun _ => combinatorics_graph_lt_lem_304 I) fun _ => hx.IsCombinatoricsGraphLePred62 y).congr fun j => ?_
    simp only [neg_zero, tensor_liouville_eq_lem_944, tensor_liouville_eq_lem_484]
    exact tensor_liouville_eq_lem_238 one_pos abs_eq_lem_546 (tensor_liouville_eq_lem_746 _)
  · rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (fun o : Bool => if o then ⟨IsCombinatoricsGraphLePred62 x y, β⟩ else ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun _ _ => 1)
      (fun _ => combinatorics_graph_lt_lem_304 I) fun o => by cases o; exacts [combinatorics_graph_lt_lem_304 I, hx.IsCombinatoricsGraphLePred62 y]).congr
      fun j => tensor_liouville_eq_of_matrix_lem_34 one_pos
        (fun _ => by simpa [tensor_liouville_eq_lem_944, TensorLiouvilleTellNs.WittSubspaceSystemNs] using abs_eq_lem_546) (fun o => ?_) _
    cases o
    · simpa [tensor_liouville_eq_lem_944, TensorLiouvilleTellNs.WittSubspaceSystemNs] using abs_eq_lem_546
    · exact tensor_liouville_eq_lem_746 _

theorem convex_measure_eq_lem_1198 (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun _ : Bool => IsCombinatoricsGraphLePred62 x) (fun _ : Bool => IsCombinatoricsGraphLePred62 x) fun _ _ => ConvexMeasureNs406.integralDef_18 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182

theorem convex_measure_eq_lem_7534 (h : CombinatoricsGraphNs448 F r) (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) : TendstoTendstoExpStruct F I x :=
  have e := convex_measure_eq_lem_1198 h0 hx
  have z : ∀ _ : Bool, IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun _ => convex_measure_eq_lem_6984 x
  convex_measure_prop_of_exp_lem_22 h hx (fun y hy => by rw [e.exp_norm_eq_lem z z true hy, exp_eq_lem_78]; simp)
    fun y hy β => e.tensor_liouville_eq_lem_650 z z true hy β 0

theorem convex_measure_eq_lem_4530 (hm : CombinatoricsGraphNs60 F F') (h : CombinatoricsGraphNs448 F r) (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) :
    TendstoTendstoExpStruct F' I x :=
  have e := convex_measure_eq_lem_1198 h0 hx
  have z : ∀ _ : Bool, IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := fun _ => convex_measure_eq_lem_6984 x
  convex_measure_prop_of_exp_lem_22 (h.matrix_lt_lem hm) hx
    (fun y hy => by rw [matrix_eq_lem_1268, e.exp_eq_lem_132 z z true hy, exp_eq_lem_78]; simp)
    fun y hy β => Eq.trans (congrArg NNReal.toReal <| (r.core_arithmetic_eq_of_matrix_lem_642 _ _ _).trans <| by
      congr 1 <;> funext o <;> cases o <;> first | rfl | simp [Tag.mvpoly_poly_eq_lem_14])
      (e.tensor_liouville_eq_lem_870 z z true hy β 0)

theorem measurable_abs_le_lem_22 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : IsNormAbsLePred σ b ≤ 1 - IsNormAbsLePred σ (-b) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hS : MeasurableSet {z : ℝ | -b ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  have h1 : (gaussianReal 0 1).real {-b / σ} = 0 := by simp [Measure.real]
  unfold IsNormAbsLePred
  conv_lhs => rw [← hm]
  rw [map_measureReal_apply (f := fun x : ℝ => -x) (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop) : MeasurableSet {z : ℝ | b ≤ σ * z}),
    ← probReal_compl_eq_one_sub hS]
  refine (measureReal_mono (s₂ := {z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) fun z hz => ?_).trans
    ((measureReal_union_le _ _).trans (by rw [h1, add_zero]))
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
    Set.mem_singleton_iff, not_le, mul_neg] at hz ⊢
  rcases (show σ * z ≤ -b by linarith).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ((eq_div_iff hσ.ne').2 (by rw [mul_comm]; exact h))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
