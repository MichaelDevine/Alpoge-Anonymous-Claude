module

public import Proofs.Measure.MeasureIntegralMatrix10
import Proofs.Measure.MeasureIntegrableIntegral16

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxNs1060
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem aux_eq_lem_11755 {N : Type} [AuxClass N] [DecidableEq N] (F : aux_sym_1917 N → M.F) (s : aux_sym_10109 N ρ κ) :
    integralCardDef F s = aux_sym_1282 s.v (fun i => F (s.x i)) s.β := by
  rw [integralCardDef, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v)
include hm aux_sym_6589
theorem integrable_lem_32 (y : κ → M.F) (β : κ → ℝ) : Integrable (matrixCardDef_6 v y β) :=
  aux_lt_lem_835 hm aux_sym_6589 y β ▸ aux_sym_6440.integrable_lt_lem _
theorem aux_eq_lem_12683 (y : κ → M.F) (β : κ → ℝ) : aux_sym_1282 v y β = aux_sym_1282 v (fun i => (y i).aux_sym_366 (β i)) 0 := by
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589]
  congr 1
  ext1
  funext b
  simp only [aux_eq_lem_1152, aux_sym_6440.aux_sym_3903, Pi.zero_apply, sub_zero]
private theorem dist_sum_le_lem_35 (y y' : κ → M.F) (β : κ → ℝ) : aux_sym_1282 v y β - aux_sym_1282 v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => AuxStruct315.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    aux_sym_6440.integrable_lem_73 ((y i).aux_sym_366 (β i)) ((y' i).aux_sym_366 (β i))
  calc aux_sym_1282 v y β - aux_sym_1282 v y' β = ∫ b, (matrixCardDef_6 v y β b - matrixCardDef_6 v y' β b) :=
        (integral_sub (integrable_lem_32 hm aux_sym_6589 y β) (integrable_lem_32 hm aux_sym_6589 y' β)).symm
    _ ≤ ∫ b, ∑ i, AuxStruct315.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_lem_32 hm aux_sym_6589 y β).sub (integrable_lem_32 hm aux_sym_6589 y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (sum_le_of_matrix_lem_20 v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← aux_sym_6440.dist_eq_lem_94 (y i) (y' i) (β i)]
        exact aux_sym_6440.integral_dist_le_lem_6 (L := M.Sub Unit) hm ((y i).aux_sym_366 (β i)) ((y' i).aux_sym_366 (β i))
theorem dist_sum_le_lem_12 (y y' : κ → M.F) (β : κ → ℝ) : |aux_sym_1282 v y β - aux_sym_1282 v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨dist_sum_le_lem_35 hm aux_sym_6589 y y' β, by simpa only [dist_comm] using dist_sum_le_lem_35 hm aux_sym_6589 y' y β⟩
theorem eq_of_nnreal_lem_316 (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * aux_sym_1282 v y β := by
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, eq_of_nnreal_lem_278, aux_sym_6440.aux_sym_1080]
theorem convex_lem_16 (y : κ → M.F) : ConvexOn ℝ Set.univ (aux_sym_1282 v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := aux_sym_6440.aux_le_lem_7189
    (le_of_nnreal_lem_66 aux_sym_6589 y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, ← aux_eq_lem_1602 hm, ← aux_eq_lem_1602 hm, ← aux_eq_lem_1602 hm] at le
end

theorem integral_lem_16 (hm : M.aux_sym_127 = 1) (y y' : M.F) (ϑ : ℝ) :
    aux_sym_1282 (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂aux_sym_6440.aux_decl_825 y y' := by
  have aux_sym_6589 : matrixDef_298 (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have aux_sym_9713 : ∀ U : M.Sub Unit, AuxStruct26.Sub.aux_sym_139 (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (AuxStruct26.Sub.aux_lem_78 U)
  have aux_sym_8596 : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_sym_6440.aux_sym_181, aux_sym_6440.aux_eq_lem_9475 _ (μ := (aux_sym_6440.aux_decl_825 y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map aux_sym_8596.aemeasurable (by fun_prop)]
  have step : (auxDef_11958 aux_sym_6589 (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (aux_eq_lem_1152 aux_sym_6589 _ _ b).trans ?_
    simp only [matrixISupDef_2, aux_sym_9713, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := aux_sym_6440.aux_decl_825 y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, aux_sym_6440.aux_eq_lem_1601, aux_sym_6440.aux_eq_lem_4120,
    aux_sym_6440.aux_eq_lem_8665] at union
  rw [map_measureReal_apply aux_sym_8596 measurableSet_Ici, pre, step, sup_comm]
  linarith [AuxStruct315.aux_sym_4634 (y.step b) (y'.step (b - ϑ))]
theorem matrix_sum_eq_lem_22 [DecidableEq ρ] (hm : M.aux_sym_127 = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    aux_sym_1282 (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).aux_sym_181 + β j) := by
  have e : ∀ j, (y j).aux_sym_181 + β j = ((y j).aux_sym_366 (β j)).aux_sym_181 := fun j => by
    rw [aux_sym_6440.aux_eq_lem_11344, show aux_sym_127 (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [aux_sym_6440.integral_lt_lem_2]
  rw [← integral_finsetSum _ fun j _ => aux_sym_6440.integrable_lt_lem _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [matrixCardDef_6, matrix_sum_eq_lem_20, Finset.sum_sub_distrib, show aux_sym_127 (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_nhds_of_matrix_lem_18 {I : Type*} (l : Filter I) {A : Type} (M : I → aux_sym_3844.{u} K) (hM : ∀ i, (M i).aux_sym_127 = 1)
    (y : ∀ i, A → (M i).F) (N : aux_sym_3844.{u} K) (hN : N.aux_sym_127 = 1) (z : A → N.F) (aux_sym_2268 : ∀ a b, (z a).aux_decl_3 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      matrixDef_298 v → Tendsto (fun i => aux_sym_1282 v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (aux_sym_1282 v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 (y i)))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : aux_sym_3844.{u} K} (x : A → P.F), aux_sym_3844.aux_sym_6360 (matrixISupDef_2 v fun k => (a k).elim ⊤ (auxDef_2234 x)) =
      auxDef_13151 v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [auxDef_13151]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, auxDef_2234, aux_sym_6440.aux_sym_8603]
  simp only [read]
  refine tendsto_nhds_of_integral_lem (fun i => aux_lem_6063 _ _ _) (aux_lem_6063 _ _ _)
    (continuous_of_matrix_lem_3 _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, aux_sym_6440.aux_sym_8603, hc.le]
    · exact aux_sym_6440.continuous_lem_199 _ (by simpa [a', hk] using aux_sym_2268 _ _)
  · simp only [fun i => integral_matrix_eq_lem (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_matrix_eq_lem hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (matrix_lem_11 v)).sub (h _ a' _ (matrix_lem_11 v))).const_sub _

section Laws
variable {N : Type} [AuxClass N] [DecidableEq N] {M : aux_sym_3844.{u} ℚ} (hm : M.aux_sym_127 = 1) (Q : aux_sym_1917 N → Prop)
  (F : aux_sym_1917 N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem of_matrix_lem_334 {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (b : ℝ) : matrixCardDef_6 t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      matrixCardDef_6 s.v (fun i => F (s.x i)) s.β b + matrixCardDef_6 s'.v (fun i => F (s'.x i)) s'.β b +
        (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s.v fun i => (F (s.x i)).step (b - s.β i)) +
            aux_sym_3844.aux_sym_6360 (matrixISupDef_2 s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [matrixCardDef_6, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem aux_lem_3318 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) :
    integralCardDef F (s.aux_sym_39 s') = integralCardDef F s + integralCardDef F s' := by
  rw [aux_eq_lem_11755, aux_eq_lem_11755, aux_eq_lem_11755, aux_sym_1282, aux_sym_1282, aux_sym_1282,
    ← integral_add (integrable_lem_32 hm h.2 _ _) (integrable_lem_32 hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (of_matrix_lem_334 F _ s s' b).trans ?_)
  rw [show (s.aux_sym_39 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, matrix_lem_71]
  simp
theorem le_of_matrix_lem_99 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (s' : aux_sym_10109 N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.AuxNs91 Q)
    (h' : s'.AuxNs91 Q) (e : p * p' = 1) (e' : p' * p = 1) (aux_sym_6589 : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integralCardDef F s' ≤ integralCardDef F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [aux_eq_lem_11755, aux_eq_lem_11755]
  refine integral_mono (integrable_lem_32 hm h'.2 _ _) (integrable_lem_32 hm h.2 _ _) fun b => ?_
  rw [matrixCardDef_6, matrixCardDef_6, card, aux_sym_6589, Matrix.mul_assoc, ← eq_of_matrix_lem_829]
  refine sub_le_sub_right ((le_of_matrix_lem_64 _ _).trans (aux_le_lem_1915 (le_of_matrix_lem_109 _ _ fun i i' aux_sym_8036 => ?_))) _
  rw [(hq i i' aux_sym_8036).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' aux_sym_8036).2 b)
theorem le_of_matrix_lem_62 {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : aux_sym_10109 N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : aux_sym_10109 N ρ' κ') (h : s.AuxNs91 Q) (h' : s'.AuxNs91 Q) (h'' : (s.aux_sym_55 w s').AuxNs91 Q) :
    integralCardDef F (s.aux_sym_39 s') ≤ integralCardDef F (s.aux_sym_55 w s') := by
  rw [aux_lem_3318 hm Q F s s' h h', aux_eq_lem_11755, aux_eq_lem_11755, aux_eq_lem_11755, aux_sym_1282, aux_sym_1282, aux_sym_1282,
    ← integral_add (integrable_lem_32 hm h.2 _ _) (integrable_lem_32 hm h'.2 _ _)]
  refine integral_mono ((integrable_lem_32 hm h.2 _ _).add (integrable_lem_32 hm h'.2 _ _))
    (integrable_lem_32 hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (of_matrix_lem_334 F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (matrix_le_lem_39 s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem card_eq_lem_103 [DecidableEq ρ] (s : aux_sym_10109 N ρ κ) (c : ℝ) (h : s.AuxNs91 Q) :
    integralCardDef F (s.aux_sym_2890 fun i => s.β i + c) = integralCardDef F s + Fintype.card ρ * c := by
  have aux_sym_6589 : matrixDef_298 s.v := h.2
  rw [aux_eq_lem_11755, aux_eq_lem_11755, aux_eq_lem_1602 hm aux_sym_6589, mul_comm, ← aux_eq_lem_7075 hm, ← aux_sym_6440.aux_eq_lem_11344, ← aux_eq_lem_7387]
  exact aux_eq_lem_1602 hm aux_sym_6589 _ _
theorem aux_eq_lem_3787 [DecidableEq κ] (s : aux_sym_10109 N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integralCardDef F (s.aux_decl_835 i q 0) = integralCardDef F s := by
  rw [aux_eq_lem_11755, aux_eq_lem_11755]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [matrixCardDef_6, matrixISupDef_2, aux_sym_10109.aux_decl_835, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using aux_eq_lem_14109 (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end aux_sym_4249
