module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiTensorLiouvilleSubset
public import Proofs.TensorLiouville.TensorLiouvilleNs2TensorLiouvilleLt

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2

variable {F F' : Flat} {I : Finset matrixDef_658} {x : ConvexMeasureNs406 matrixDef_658} {r : PolynomialRingsNs2058 (ConvexMeasureNs406 matrixDef_658) (ConvexMeasureNs406 matrixDef_658)}

theorem convex_measure_eq_lem_6984 (x : ConvexMeasureNs406 matrixDef_658) : IsCombinatoricsGraphLePred62 x 0 = ConvexMeasureNs406.mvpoly_poly_eq_lem_20 := ite_eq_left le_rfl

theorem exp_eq_lem_78 (I : Finset matrixDef_658) (x : ConvexMeasureNs406 matrixDef_658) : combinatoricsGraphDef_620 I x ^ 2 = ConvexMeasureNs406.integralDef_18 I x x :=
  Real.sq_sqrt (convex_measure_le_lem_1726 I x)

theorem convex_measure_prop_of_exp_lem_22 (h : CombinatoricsGraphNs448 F r) (hx : CombinatoricsGraphNs406 I x)
    (one : ∀ y ≥ (0 : ℝ), r.mvpoly_poly_eq_lem ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩ ⟨IsCombinatoricsGraphLePred62 x y, 0⟩ = Real.exp (y ^ 2 * combinatoricsGraphDef_620 I x ^ 2 / 2))
    (two : ∀ y ≥ (0 : ℝ), ∀ β, r.IsCardExistsPred (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (fun o : Bool => if o then ⟨IsCombinatoricsGraphLePred62 x y, β⟩ else ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) = expIntegralDef (y * combinatoricsGraphDef_620 I x) β 0) :
    TendstoTendstoExpStruct F I x where
  one y hy := by
    rw [← one y hy]
    refine (h I (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun _ : Unit => ⟨IsCombinatoricsGraphLePred62 x y, 0⟩) 1 (fun _ => combinatorics_graph_lt_lem_304 I)
      fun _ => hx.IsCombinatoricsGraphLePred62 y).congr fun j => ?_
    simp only [neg_zero, tensor_liouville_eq_lem_944]
    rw [tensor_liouville_eq_lem_484]
    exact tensor_liouville_eq_lem_238 one_pos abs_eq_lem_546 (tensor_liouville_eq_lem_746 _)
  two y hy β := by
    rw [← two y hy β]
    refine (h I (fun _ : Unit => ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩) (fun o : Bool => if o then ⟨IsCombinatoricsGraphLePred62 x y, β⟩ else ⟨ConvexMeasureNs406.mvpoly_poly_eq_lem_20, 0⟩)
      (fun _ _ => 1) (fun _ => combinatorics_graph_lt_lem_304 I) fun o => ?_).congr fun j => tensor_liouville_eq_of_matrix_lem_34 one_pos (fun _ => ?_)
        (fun o => ?_) _
    · cases o
      exacts [combinatorics_graph_lt_lem_304 I, hx.IsCombinatoricsGraphLePred62 y]
    · rw [neg_zero, tensor_liouville_eq_lem_944]
      exact abs_eq_lem_546
    · cases o
      · change ((tensorLiouvilleDef_174 I j ConvexMeasureNs406.mvpoly_poly_eq_lem_20).up 0).WittSubspaceSystemNs
        rw [tensor_liouville_eq_lem_944]
        exact abs_eq_lem_546
      · exact tensor_liouville_eq_lem_746 _

theorem convex_measure_eq_lem_1198 (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) :
    TensorLiouvilleNs56 r (fun _ : Bool => IsCombinatoricsGraphLePred62 x) (fun _ : Bool => IsCombinatoricsGraphLePred62 x) fun _ _ => ConvexMeasureNs406.integralDef_18 I x x :=
  h0.chain I (fun _ => x) (fun _ => hx.1) hx.combinatorics_graph_le_lem_182

theorem convex_measure_eq_lem_7534 (h : CombinatoricsGraphNs448 F r) (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) : TendstoTendstoExpStruct F I x := by
  have hf := convex_measure_eq_lem_1198 h0 hx
  refine convex_measure_prop_of_exp_lem_22 h hx (fun y hy => ?_) fun y hy β => ?_
  · rw [hf.exp_norm_eq_lem (fun _ => convex_measure_eq_lem_6984 x) (fun _ => convex_measure_eq_lem_6984 x) true hy, exp_eq_lem_78, sub_zero, zero_add]
  · exact hf.tensor_liouville_eq_lem_650 (fun _ => convex_measure_eq_lem_6984 x) (fun _ => convex_measure_eq_lem_6984 x) true hy β 0

theorem convex_measure_eq_lem_4530 (hm : CombinatoricsGraphNs60 F F') (h : CombinatoricsGraphNs448 F r) (h0 : CombinatoricsGraphNs402 r) (hx : CombinatoricsGraphNs406 I x) : TendstoTendstoExpStruct F' I x := by
  have hf := convex_measure_eq_lem_1198 h0 hx
  refine convex_measure_prop_of_exp_lem_22 (h.matrix_lt_lem hm) hx (fun y hy => ?_) fun y hy β => ?_
  · rw [matrix_eq_lem_1268, hf.exp_eq_lem_132 (fun _ => convex_measure_eq_lem_6984 x) (fun _ => convex_measure_eq_lem_6984 x) true hy, exp_eq_lem_78, sub_zero, zero_add]
  · refine Eq.trans ?_ (hf.tensor_liouville_eq_lem_870 (fun _ => convex_measure_eq_lem_6984 x) (fun _ => convex_measure_eq_lem_6984 x) true hy β 0)
    refine congrArg NNReal.toReal ((r.core_arithmetic_eq_of_matrix_lem_642 _ _ _).trans ?_)
    congr 1
    · funext o
      cases o <;> rfl
    · funext _
      simp [Tag.mvpoly_poly_eq_lem_14]

theorem measurable_abs_le_lem_22 {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : IsNormAbsLePred σ b ≤ 1 - IsNormAbsLePred σ (-b) := by
  have hmeas : MeasurableSet {z : ℝ | -b ≤ σ * z} := measurableSet_le measurable_const (by fun_prop)
  have hneg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hsym : IsNormAbsLePred σ b = (gaussianReal 0 1).real {z | σ * z ≤ -b} := by
    rw [← hneg, map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const), IsNormAbsLePred]
    congr 1
    ext z
    simp
  have hsub : {z | σ * z ≤ -b} ⊆ {z | -b ≤ σ * z}ᶜ ∪ {-b / σ} := fun z hz => by
    by_cases h : -b ≤ σ * z
    · exact Or.inr (eq_div_of_mul_eq hσ.ne' (by rw [mul_comm]; exact le_antisymm hz h))
    · exact Or.inl h
  have hatom : (gaussianReal 0 1).real {-b / σ} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero]
  calc IsNormAbsLePred σ b ≤ (gaussianReal 0 1).real ({z | -b ≤ σ * z}ᶜ ∪ {-b / σ}) := hsym ▸ measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real {z | -b ≤ σ * z}ᶜ + (gaussianReal 0 1).real {-b / σ} := measureReal_union_le _ _
    _ = 1 - IsNormAbsLePred σ (-b) := by rw [probReal_compl_eq_one_sub hmeas, hatom, add_zero, IsNormAbsLePred]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs2
