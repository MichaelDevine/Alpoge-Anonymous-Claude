module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExists
import Proofs.ConvexMeasure.ConvexMeasureNs262TendstoEqCont

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs262
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem convex_measure_eq_lem_5310 {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] (F : ConvexMeasureNs406 N → M.F) (s : WittSubspaceNs1120 N ρ κ) :
    convexMeasureDef_412 F s = diff_matrix_det_eq_lem s.v (fun i => F (s.x i)) s.β := by
  rw [convexMeasureDef_412, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
include hm core_arithmetic_eq_lem_15176
theorem integrable_eq_lem_80 (y : κ → M.F) (β : κ → ℝ) : Integrable (IsMatrixCardMatrixLtPred v y β) :=
  convex_measure_lt_lem_248 hm core_arithmetic_eq_lem_15176 y β ▸ FilteredRingGrading.integrable_integral_lt_lem _
theorem sum_le_lem_1168 (y : κ → M.F) (β : κ → ℝ) : diff_matrix_det_eq_lem v y β = diff_matrix_det_eq_lem v (fun i => (y i).convex_measure_eq_lem_126 (β i)) 0 := by
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176]
  congr 1
  ext1
  funext b
  simp only [convex_measure_eq_lem_560, FilteredRingGrading.convex_measure_eq_zero_lem_412, Pi.zero_apply, sub_zero]
private theorem integrable_sum_le_lem_2 (y y' : κ → M.F) (β : κ → ℝ) : diff_matrix_det_eq_lem v y β - diff_matrix_det_eq_lem v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => ConvexMeasureNs2062.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    FilteredRingGrading.integrable_eq_lem_178 ((y i).convex_measure_eq_lem_126 (β i)) ((y' i).convex_measure_eq_lem_126 (β i))
  calc diff_matrix_det_eq_lem v y β - diff_matrix_det_eq_lem v y' β = ∫ b, (IsMatrixCardMatrixLtPred v y β b - IsMatrixCardMatrixLtPred v y' β b) :=
        (integral_sub (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β) (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y' β)).symm
    _ ≤ ∫ b, ∑ i, ConvexMeasureNs2062.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β).sub (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (sum_le_of_matrix_lem_36 v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← FilteredRingGrading.convex_measure_eq_lem_4590 (y i) (y' i) (β i)]
        exact FilteredRingGrading.integral_le_lem_114 (L := M.Sub Unit) hm ((y i).convex_measure_eq_lem_126 (β i)) ((y' i).convex_measure_eq_lem_126 (β i))
theorem abs_sum_le_lem_64 (y y' : κ → M.F) (β : κ → ℝ) : |diff_matrix_det_eq_lem v y β - diff_matrix_det_eq_lem v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨integrable_sum_le_lem_2 hm core_arithmetic_eq_lem_15176 y y' β, by simpa only [dist_comm] using integrable_sum_le_lem_2 hm core_arithmetic_eq_lem_15176 y' y β⟩
theorem convex_measure_eq_lem_4340 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    diff_matrix_det_eq_lem v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * diff_matrix_det_eq_lem v y β := by
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_3904, FilteredRingGrading.integral_le_lem_12]
theorem convex_eq_lem_22 (y : κ → M.F) : ConvexOn ℝ Set.univ (diff_matrix_det_eq_lem v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := FilteredRingGrading.integrable_le_lem_14
    (convex_measure_le_lem_1486 core_arithmetic_eq_lem_15176 y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [FilteredRingGrading.convex_measure_eq_lem_1062, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, ← convex_measure_eq_lem_732 hm, ← convex_measure_eq_lem_732 hm, ← convex_measure_eq_lem_732 hm] at le
end

theorem integral_eq_lem_304 (hm : M.mass_2 = 1) (y y' : M.F) (ϑ : ℝ) :
    diff_matrix_det_eq_lem (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂FilteredRingGrading.complex_analytic_eq_lem_698 y y' := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have matrix_eq_lem_2682 : ∀ U : M.Sub Unit, CoreArithmeticNs170.Sub.suppSumDef (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (CoreArithmeticNs170.Sub.matrix_eq_lem U)
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, FilteredRingGrading.convex_measure_eq_lem_4284 _ (μ := (FilteredRingGrading.complex_analytic_eq_lem_698 y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map measurable_exp_eq_of_cont_lem_2.aemeasurable (by fun_prop)]
  have step : (convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (convex_measure_eq_lem_560 core_arithmetic_eq_lem_15176 _ _ b).trans ?_
    simp only [matrixDef_148, matrix_eq_lem_2682, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := FilteredRingGrading.complex_analytic_eq_lem_698 y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, FilteredRingGrading.tendsto_eq_lem_66, FilteredRingGrading.convex_measure_eq_lem_1912,
    FilteredRingGrading.measurable_eq_lem_130] at union
  rw [map_measureReal_apply measurable_exp_eq_of_cont_lem_2 measurableSet_Ici, pre, step, sup_comm]
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (y.step b) (y'.step (b - ϑ))]
theorem matrix_sum_eq_lem_192 [DecidableEq ρ] (hm : M.mass_2 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    diff_matrix_det_eq_lem (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).integrable_integral_eq_of_tendsto_lem + β j) := by
  have e : ∀ j, (y j).integrable_integral_eq_of_tendsto_lem + β j = ((y j).convex_measure_eq_lem_126 (β j)).integrable_integral_eq_of_tendsto_lem := fun j => by
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_802, show mass_2 (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [FilteredRingGrading.integral_le_lem_112]
  rw [← integral_finsetSum _ fun j _ => FilteredRingGrading.integrable_integral_lt_lem _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [IsMatrixCardMatrixLtPred, matrix_sum_eq_lem_162, Finset.sum_sub_distrib, show mass_2 (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem convex_measure_prop_of_matrix_tendsto_lem_2 {I : Type*} (l : Filter I) {A : Type} (M : I → ConvexMeasureNs826.{u} K) (hM : ∀ i, (M i).mass_2 = 1)
    (y : ∀ i, A → (M i).F) (N : ConvexMeasureNs826.{u} K) (hN : N.mass_2 = 1) (z : A → N.F) (sum_le_lem_288 : ∀ a b, (z a).schemes_curves_eq_lem_2 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      IsMatrixMatrixExistsPred18 v → Tendsto (fun i => diff_matrix_det_eq_lem v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (diff_matrix_det_eq_lem v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 (y i)))) l
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : ConvexMeasureNs826.{u} K} (x : A → P.F), ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun k => (a k).elim ⊤ (convexMeasureDef_148 x)) =
      matrixMatrixDef_286 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [matrixMatrixDef_286]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, convexMeasureDef_148, FilteredRingGrading.convex_measure_ne_zero_lem_168]
  simp only [read]
  refine tendsto_eq_of_cont_lem (fun i => cont_matrix_eq_lem_6 _ _ _) (cont_matrix_eq_lem_6 _ _ _)
    (cont_prop_of_matrix_lem_4 _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, FilteredRingGrading.convex_measure_ne_zero_lem_168, hc.le]
    · exact FilteredRingGrading.cont_eq_lem_342 _ (by simpa [a', hk] using sum_le_lem_288 _ _)
  · simp only [fun i => matrix_card_integral_eq_lem (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      matrix_card_integral_eq_lem hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (matrix_card_eq_zero_lem v)).sub (h _ a' _ (matrix_card_eq_zero_lem v))).const_sub _

section Laws
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {M : ConvexMeasureNs826.{u} ℚ} (hm : M.mass_2 = 1) (Q : ConvexMeasureNs406 N → Prop)
  (F : ConvexMeasureNs406 N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem convex_measure_eq_of_matrix_lem_138 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (b : ℝ) : IsMatrixCardMatrixLtPred t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      IsMatrixCardMatrixLtPred s.v (fun i => F (s.x i)) s.β b + IsMatrixCardMatrixLtPred s'.v (fun i => F (s'.x i)) s'.β b +
        (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [IsMatrixCardMatrixLtPred, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem convex_measure_eq_lem_780 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.core_arithmetic_prop_lem_8 s') = convexMeasureDef_412 F s + convexMeasureDef_412 F s' := by
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, diff_matrix_det_eq_lem,
    ← integral_add (integrable_eq_lem_80 hm h.2 _ _) (integrable_eq_lem_80 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (convex_measure_eq_of_matrix_lem_138 F _ s s' b).trans ?_)
  rw [show (s.core_arithmetic_prop_lem_8 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matrix_eq_lem_1528]
  simp
theorem convex_measure_le_of_matrix_lem_20 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (s' : WittSubspaceNs1120 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.CoreArithmeticModelNs Q)
    (h' : s'.CoreArithmeticModelNs Q) (e : p * p' = 1) (e' : p' * p = 1) (core_arithmetic_eq_lem_15176 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : convexMeasureDef_412 F s' ≤ convexMeasureDef_412 F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  refine integral_mono (integrable_eq_lem_80 hm h'.2 _ _) (integrable_eq_lem_80 hm h.2 _ _) fun b => ?_
  rw [IsMatrixCardMatrixLtPred, IsMatrixCardMatrixLtPred, card, core_arithmetic_eq_lem_15176, Matrix.mul_assoc, ← matrix_linear_eq_of_matrix_lem_1252]
  refine sub_le_sub_right ((matrix_le_lem_96 _ _).trans (core_arithmetic_le_lem_1328 (matrix_linear_le_of_matrix_lem_28 _ _ fun i i' coeff_ne_zero_of_val_lem => ?_))) _
  rw [(hq i i' coeff_ne_zero_of_val_lem).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' coeff_ne_zero_of_val_lem).2 b)
theorem convex_measure_le_of_matrix_lem_10 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : WittSubspaceNs1120 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : WittSubspaceNs1120 N ρ' κ') (h : s.CoreArithmeticModelNs Q) (h' : s'.CoreArithmeticModelNs Q) (h'' : (s.core_arithmetic_prop_of_matrix_lem w s').CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.core_arithmetic_prop_lem_8 s') ≤ convexMeasureDef_412 F (s.core_arithmetic_prop_of_matrix_lem w s') := by
  rw [convex_measure_eq_lem_780 hm Q F s s' h h', convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, diff_matrix_det_eq_lem,
    ← integral_add (integrable_eq_lem_80 hm h.2 _ _) (integrable_eq_lem_80 hm h'.2 _ _)]
  refine integral_mono ((integrable_eq_lem_80 hm h.2 _ _).add (integrable_eq_lem_80 hm h'.2 _ _))
    (integrable_eq_lem_80 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (convex_measure_eq_of_matrix_lem_138 F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (matrix_le_lem_174 s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem card_eq_lem_354 [DecidableEq ρ] (s : WittSubspaceNs1120 N ρ κ) (c : ℝ) (h : s.CoreArithmeticModelNs Q) :
    convexMeasureDef_412 F (s.convexMeasureDef_232 fun i => s.β i + c) = convexMeasureDef_412 F s + Fintype.card ρ * c := by
  have core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 s.v := h.2
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, mul_comm, ← card_lt_lem_30 hm, ← FilteredRingGrading.convex_measure_eq_zero_lem_802, ← convex_measure_eq_lem_3356]
  exact convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176 _ _
theorem convex_measure_eq_lem_1776 [DecidableEq κ] (s : WittSubspaceNs1120 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    convexMeasureDef_412 F (s.combinatorics_graph_eq_lem_4342 i q 0) = convexMeasureDef_412 F s := by
  rw [convex_measure_eq_lem_5310, convex_measure_eq_lem_5310]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [IsMatrixCardMatrixLtPred, matrixDef_148, WittSubspaceNs1120.combinatorics_graph_eq_lem_4342, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using matrix_eq_lem_2590 (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end PlacedTensorLiouville
