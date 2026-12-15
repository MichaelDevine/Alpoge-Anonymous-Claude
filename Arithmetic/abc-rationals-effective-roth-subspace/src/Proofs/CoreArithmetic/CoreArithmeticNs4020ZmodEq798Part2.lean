import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {j : ℕ}

private theorem zmod_eq_lem_798 {m : ℕ} (E₁ E₂ : towerBound → ZMod m) : mvpolyPolyDef_42 E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [mvpolyPolyDef_42]

private theorem zmod_eq_lem_422 {m : ℕ} (E₁ E₂ : towerBound → ZMod m) : mvpolyPolyDef_42 E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [mvpolyPolyDef_42]

private theorem core_arithmetic_prop_of_zmod_lem_16 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ L) ∧ MatrixLinearNs1134 (zmodZmodDef_138 p j ∘ L) ∧ Indep (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_138 p j ∘ L) :=
  convex_measure_iff_lem_102.1 (convex_measure_prop_of_bij_lem_18 hL (zmod_exists_of_bij_lem j))

private theorem core_arithmetic_lt_lem_660 {c : ℝ≥0} {x : ConvexMeasureNs1340 W j} (hx : ConvexMeasureStruct116 x) : ConvexMeasureStruct116 (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  · simp only [pre]
    rw [convex_measure_eq_lem_3814, smul_comm, convex_measure_eq_lem_5350 g e.1, hx.eqv g _ L₁]
    rfl
  · exact (convex_measure_eq_lem_350 ind ((convex_measure_eq_lem_3042 e.1).smul c) ((closed_abs_eq_lem_2 _).1.smul c _ (convex_measure_eq_lem_6708 e.1)) (hx.eqv.polynomial_rings_exists_lem L₁)).2
      (hx.coreArithmeticDef_824 _ L₁)

omit [W.IsDense] in
private theorem zmod_eq_lem_786 (c : ℝ≥0) : ConvexMeasureStruct116 fun E : towerBound → ZMod (p ^ j) => c • IsMvpolyPolyIdealEqZeroPred12 W E :=
  ⟨fun g E hE => by rw [smul_comm, convex_measure_eq_lem_5350 g hE.1], fun _ hE => (convex_measure_eq_lem_3042 hE.1).smul c⟩

omit [W.IsDense] in
private theorem zmod_eq_lem_514 (c : ℝ≥0) {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    pre c (fun E : towerBound → ZMod (p ^ j) => c • IsMvpolyPolyIdealEqZeroPred12 W E) L = c • IsMvpolyPolyIdealEqZeroPred12 W L := by
  have split : IsMvpolyPolyIdealEqZeroPred12 W L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_138 p j ∘ L) :=
    (convex_measure_eq_lem_5488 (fun _ _ e => (zmod_exists_of_bij_lem j).1 e) (convex_measure_exists_lem_434 (fun y => (zmodZmodDef_58 p 0 y, zmodZmodDef_138 p j y)) L)).trans
      (convex_measure_eq_zero_lem_1022 (core_arithmetic_prop_of_zmod_lem_16 hL).2.2).1
  simp only [pre]
  rw [split, convex_measure_eq_lem_5054]

private theorem core_arithmetic_prop_lem_2016 (h_step_hyp_29370 : IsPrimeEqPred74) {c : ℝ≥0} {x x' : ConvexMeasureNs1340 W j} (hx : ConvexMeasureStruct116 x) (hF : Le x fun E => c • IsMvpolyPolyIdealEqZeroPred12 W E)
    (hx' : ConvexMeasureStruct116 x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h_step_hyp_29370 hx hF hx' L L' hL 1
  have zero := h_step_hyp_29370 hx hF hx' L L' hL 0
  rw [zmod_eq_lem_798, zmod_eq_lem_798, h _ _ (combinatorics_graph_prop_lem_866 hL (bij_zmod_eq_lem_8 j) (bij_zmod_eq_lem_8 j))] at one
  rw [zmod_eq_lem_422, zmod_eq_lem_422] at zero
  rw [one, zero]

theorem core_arithmetic_eq_lem_9898 (h_step_hyp_36384 : IsPrimeEqPred74) : IsPrimeEqPred72 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨core_arithmetic_lt_lem_660 hx, fun L L' hL => ?_, fun x' hx' h => core_arithmetic_prop_lem_2016 h_step_hyp_36384 hx hF hx' h⟩
  have := core_arithmetic_prop_lem_2016 h_step_hyp_36384 hx hF (zmod_eq_lem_786 c) hF L L' hL
  rwa [zmod_eq_lem_514 c (convex_measure_iff_lem_102.1 hL).2.1] at this

end Arithmetic2.E.CoreArithmeticNs4020
