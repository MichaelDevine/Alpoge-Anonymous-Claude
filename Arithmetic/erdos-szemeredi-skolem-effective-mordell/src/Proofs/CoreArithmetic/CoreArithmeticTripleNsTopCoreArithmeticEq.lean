module
public import Proofs.ConvexMeasure.MatrixLinearNs370FConvexMeasureNs1340
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLe

@[expose] public section
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
open CoreArithmeticNs3666 MatrixLinearNs370

section ConvexMeasureNs2000
variable {Γ Δ : Type}

private theorem core_arithmetic_eq_lem_22478 {Z : towerBound → Γ} {MatrixLinearNs2518 : ℕ → towerBound → Δ} {g : ℕ → convexMeasureDef_312} (h : TendstoStruct2 Z MatrixLinearNs2518 g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => MatrixLinearNs2518 l ω) Z := by
  induction N with
  | zero => exact (CoreArithmeticNs3634.core_arithmetic_eq_lem_12518 (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (MatrixLinearNs2518 (N + 1)) (mvpoly_poly_eq_lem_28 (fun ω (l : Fin (N + 1)) => MatrixLinearNs2518 l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.convex_measure_eq_lem_18 ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] [Fintype Δ]

theorem convex_measure_le_lem_3418 {Z : towerBound → Γ} {e : towerBound → Δ} (he : MatrixLinearNs1134 e) (ind : Indep e Z) {Ξ x a b : W.M.F} (h_step_hyp_60028 : ConvexMeasureConeNs2 Z Ξ)
    (hx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z e) x) (hN : ConvexMeasureConeNs14 a) (ha : ConvexMeasureConeNs2 e a) (hb : ConvexMeasureConeNs2 Z b) (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ x (a ⊞₂ b))
    (matrix_linear_eq_lem_3368 : ∀ {Θ : Type} (V : towerBound → Θ), Indep V Z →
      ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826 ∧ FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 b ∧ ∀ y, ConvexMeasureConeNs2 V y → FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) : norm_integral_eq_of_measurable_lem (absDef_484 Z x) ≤ norm_integral_eq_of_measurable_lem b := by
  obtain ⟨MatrixLinearNs2518, g, rfl, h_step_hyp_30830⟩ := ConvexMeasureNs1308.convex_measure_exists_lem_2 he ind
  have h_eq_hyp_6146 := (tendsto_le_lem_42 h_step_hyp_30830 hx).2
  have h_eq_hyp_468 := (tendsto_le_lem_42 h_step_hyp_30830 (ConvexMeasureNs1308.convex_measure_eq_lem_178 (ha.mono (CoreArithmeticNs3634.inj_eq_lem_156 Z _)) (hb.mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 Z _)))).2
  rw [convex_measure_eq_lem_982 ind (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 Z) hN ha hb, ConvexMeasureNs1308.convex_measure_eq_lem_4636 hb] at h_eq_hyp_468
  have d3 := ConvexMeasureNs344.convex_measure_le_of_tendsto_lem_18 (Ξ := Ξ) h_eq_hyp_6146 h_eq_hyp_468 fun N => by
    obtain ⟨h_step_hyp_16826, h_step_hyp_14858, h_step_hyp_5644, keep⟩ := matrix_linear_eq_lem_3368 _ (core_arithmetic_eq_lem_22478 h_step_hyp_30830 N)
    refine ⟨Ξ, h_step_hyp_16826, h_step_hyp_14858, fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [convex_measure_eq_lem_3814, hb _ (h_step_hyp_30830.keep i)]
      refine (ConvexMeasureNs878.abs_prop_lem_42 h_step_hyp_14858).box _ (keep _ ?_) _ h_step_hyp_5644
      exact (h_step_hyp_30830.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [MatrixLinearExpansionNs, ← h_step_hyp_60028 _ (h_step_hyp_30830.keep i), ConvexMeasureNs344.convex_measure_eq_lem_4702]
      exact sum_ne_zero_of_abs_lem
  exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end ConvexMeasureNs2000

section Top
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))}

theorem core_arithmetic_eq_lem_3522 (hL : MatrixLinearNs1134 L) : Indep (zmodZmodDef_58 p j ∘ L) (zmodZmodDef p j ∘ L) :=
  (CombinatoricsGraphVarNs.combinatorics_graph_prop_of_disjoint_lem_6 hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4898 (by simp))
    (CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_1318 fun _ _ e => (CombinatoricsGraphVarNs.combinatorics_graph_iff_of_zmod_lem_6 j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem abs_eq_of_zmod_lem_12 (L : towerBound → ZMod (p ^ (j + 1))) : IsConvexMeasureEqPred184 L (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ L) (zmodZmodDef_58 p j ∘ L)) :=
  fun _ _ e => CombinatoricsGraphVarNs.zmod_iff_lem_80 fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (CombinatoricsGraphVarNs.combinatorics_graph_iff_of_zmod_lem_6 j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem core_arithmetic_eq_lem_7946 (hL : MatrixLinearNs1134 L) : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ L) (matrixDerivDef_4 W (j + 1) L) :=
  (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i hi => (convex_measure_eq_lem_6708 (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← zmod_iff_lem_56 le j.le_succ, ← zmod_iff_lem_56 le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem core_arithmetic_eq_lem_21416 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) :
    convexMeasureDef_818 D (j + 1) γ L = D.zmod_eq_of_measurable_lem_2 (γ j) (zmodZmodDef_58 p j ∘ L) ⊞₂ convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (CombinatoricsGraphVarNs.combinatorics_graph_lt_lem_636 hL)
  rw [convexMeasureDef_818, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), convex_measure_eq_lem_5090]
  refine congrArg _ (ConvexMeasureNs878.convex_measure_eq_lem_5068 fun i hi => congrArg _ (funext fun ω => ?_))
  exact (zmod_eq_lem_558 (Finset.mem_range.1 hi) j.le_succ _).symm

theorem convex_measure_exists_lem_304 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) {Θ : Type} (V : towerBound → Θ)
    (hV : Indep V (zmodZmodDef p j ∘ L)) : ∃ h_step_hyp_16826, FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 ∧
      FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 (convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L)) ∧ ∀ y, ConvexMeasureConeNs2 V y → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W (j + 1) L) h_step_hyp_16826 y := by
  obtain ⟨e, he, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod p) (hV.2.1.mvpoly_poly_eq_lem_28 hV.1)
  obtain ⟨g, move, keep⟩ := CoreArithmeticNs3634.convex_measure_eq_lem_6604 (CombinatoricsGraphVarNs.combinatorics_graph_subset_lem_4 hL j.lt_succ_self) he (core_arithmetic_eq_lem_3522 hL) (CoreArithmeticNs3634.core_arithmetic_eq_lem_12518 ind)
  have hL' := hL.convex_measure_eq_lem_1760 g
  have low : zmodZmodDef p j ∘ convex_measure_eq_lem_1760 g L = zmodZmodDef p j ∘ L := keep
  have top : zmodZmodDef_58 p j ∘ convex_measure_eq_lem_1760 g L = e := move
  have h_step_hyp_13374 : Indep (convex_measure_eq_lem_1760 g L) V := (ind.convex_measure_eq_lem_18 hV.symm).1.mono
    (fun _ _ e => abs_eq_of_zmod_lem_12 (convex_measure_eq_lem_1760 g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.core_arithmetic_ne_zero_lem_424 h_step_hyp_13374
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, h_step_hyp_56152⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hL' hB
  have statement_type_bridge : matrixDerivDef_4 W (j + 1) (convex_measure_eq_lem_1760 g L) = matrixDerivDef_4 W (j + 1) L := by
    rw [← zmod_eq_lem_108 _ g L hL, core_arithmetic_eq_lem_7946 hL g keep]
  rw [statement_type_bridge] at matrix_linear_eq_lem_3368 polynomial_rings_prop_lem_2038 h_step_hyp_56152
  refine ⟨_, matrix_linear_eq_lem_3368, ?_, fun y hy => h_step_hyp_56152 y (hy.IsTensorLiouvilleLtPred off)⟩
  have up : convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ convex_measure_eq_lem_1760 g L) = _ := convex_measure_lt_of_zmod_lem_18 j.le_succ hγ hL'
  rw [← low, up]
  refine polynomial_rings_prop_lem_2038 _ fun i => ?_
  split_ifs
  exacts [hγ i, ConvexMeasureNs1140.const 0]

theorem core_arithmetic_le_lem_3904 (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) (hL : MatrixLinearNs1134 L) {x : W.M.F} (hx : ConvexMeasureConeNs2 L x)
    (sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) x (convexMeasureDef_818 D (j + 1) γ L)) :
    norm_integral_eq_of_measurable_lem (absDef_484 (zmodZmodDef p j ∘ L) x) ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_818 D j γ (zmodZmodDef p j ∘ L)) := by
  have top := CombinatoricsGraphVarNs.combinatorics_graph_subset_lem_4 hL j.lt_succ_self
  rw [core_arithmetic_eq_lem_21416 hγ hL] at sum_ne_zero_of_abs_lem
  exact convex_measure_le_lem_3418 top (core_arithmetic_eq_lem_3522 hL) (core_arithmetic_eq_lem_7946 hL) (hx.mono (abs_eq_of_zmod_lem_12 L)) ((D.convex_measure_eq_lem_1910 (hγ j)).coreArithmeticDef_824 _ top)
    ((D.eqv _ (hγ j)).polynomial_rings_exists_lem top) ((convex_measure_eq_lem_2480 hγ).eqv.polynomial_rings_exists_lem (hL.comp (inj_zmod_eq_lem_18 j.le_succ))) sum_ne_zero_of_abs_lem
    (convex_measure_exists_lem_304 hγ hL)
end Top

end PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticTripleNs
