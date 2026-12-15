module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M]
  {T : ConvexMeasureNs1988 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_ne_zero_lem_650 (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  exact Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_, Function.ne_iff.2 ⟨_,
    prod_ne_zero_iff.2 fun _ _ => hx⟩⟩⟩

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem sum_mem_lem_348 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) :
    (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ x = ∑ m ∈ Fintype.piFinset MatrixLinearNs2340,
      if ∀ a, x (.inr a) = m (node a) then
      T.abelian_heights_le_lem (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [ConvexMeasureNs1988.abelian_heights_le_lem, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) (fun _ => M)).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine (sum_subset (subset_univ (Fintype.piFinset MatrixLinearNs2340)) fun m _ hm => ?_).symm.trans
    (sum_congr rfl fun m hm => ?_)
  · have : ¬ ∀ b, m b ∈ MatrixLinearNs2340 b := fun h => hm (Fintype.mem_piFinset.2 h)
    simp [Equiv.arrowProdEquivProdArrow, ConvexMeasureNs1988.coreArithmeticDef_88, this]
  · by_cases h : ∀ a, x (.inr a) = m (node a) <;>
      simp [Equiv.arrowProdEquivProdArrow, ConvexMeasureNs1988.coreArithmeticDef_88, ConvexMeasureNs1988.abelian_heights_le_lem, h, Fintype.mem_piFinset.1 hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem core_arithmetic_nonempty_lem_4 {node : A → B} {MatrixLinearNs2340 : B → Finset M} {u : B → Z × M → W}
    {θ : B → Z × M → ℚ} (h : (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ ≠ 0) (b : B) : (MatrixLinearNs2340 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [sum_mem_lem_348, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty]
  rfl

omit [Fintype W] in
theorem core_arithmetic_eq_lem_22902 (F : LogPlacedTensorCost Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G)
    (h : ∀ u θ, T.abelian_heights_le_lem u θ ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (T.abelian_heights_le_lem u θ) y) ≤ s) :
    IsCoreArithmeticPropPred92 F T y node pos s fun _ => G := by
  classical
  intro M _ MatrixLinearNs2340 u θ h0
  have coeff_ne_zero_of_val_lem := core_arithmetic_nonempty_lem_4 h0
  have hS := funext (sum_mem_lem_348 T node MatrixLinearNs2340 u θ)
  simp only [← Finset.sum_fn] at hS
  rw [hS, ← sum_coe_sort] at h0 ⊢
  refine (F.log_card_sum_le_lem_2 _ _ (fun m hm => (F.tensor_liouville_le_of_prod_lem Sum.inl _
    (T.abelian_heights_le_lem (fun b z => u b (z, m.1 b)) (fun b z => θ b (z, m.1 b)))
    (fun p => p.rec (fun _ _ => 1) fun a x => if x = m.1 (node a) then 1 else 0) (fun _ x => x)
    (fun z => ?_) _).trans
    (h _ _ fun hc => hm (funext fun z => ?_))) h0).trans ?_
  · by_cases hc : ∀ a, z (.inr a) = m.1 (node a) <;>
      simp [hc, Fintype.prod_sum_type, Fintype.prod_boole]
  · simp [hc]
  · rw [Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod,
      Real.log_prod fun b _ => Nat.cast_ne_zero.2 (coeff_ne_zero_of_val_lem b).card_pos.ne', mul_sum]
    exact add_le_add le_rfl
      (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg _))

open Classical in
private def IsAbsSumMemPred (node : A → B) (MatrixLinearNs2340 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (z : B → Z) (w : B → W) :
    V ⊕ B → (∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ MatrixLinearNs2340 b,
    if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem prod_eq_of_sum_lem_28 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, IsAbsSumMemPred node MatrixLinearNs2340 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  rw [PlacedTensorLiouville.push, sum_mem_lem_348]
  symm
  rw [Fintype.sum_prod_type]
  trans ∑ z : B → Z, ∑ m ∈ Fintype.piFinset MatrixLinearNs2340, if ∀ a, ξ (.inr (node a)) (.inr a) = m (node a)
    then (∏ b, θ b (z b, m b)) * T z (fun b => u b (z b, m b)) fun v => ξ (.inl v) (.inl v) else 0
  · refine sum_congr rfl fun z _ => ?_
    simp only [Fintype.prod_sum_type, IsAbsSumMemPred, prod_const_one, one_mul, prod_univ_sum,
      Fintype.prod_ite_zero, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_eq_single (fun b => u b (z b, m b))
      fun w hw => ite_eq_right fun h => hw (funext fun b => (h b).2.symm)]
    exact if_congr ⟨fun h a => (h _).1 a rfl, fun h b => ⟨fun a ha => ha ▸ h a, rfl⟩⟩ rfl rfl
  · rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    by_cases h : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [h, ConvexMeasureNs1988.abelian_heights_le_lem]

theorem log_card_prop_lem_4 (F : LogPlacedTensorCost Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (core_arithmetic_eq_lem_4396 (T z w) y) ≤ s) : IsCoreArithmeticPropPred92 F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ MatrixLinearNs2340 u θ h0
  set S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, IsAbsSumMemPred node MatrixLinearNs2340 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hp : PlacedTensorLiouville.push (Sum.map id node) ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) = ∑ l, S l := by
    funext ξ
    rw [prod_eq_of_sum_lem_28, Finset.sum_apply]
  have e : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  rw [e, ← F.push' (Sum.map id node), hp]
  refine (F.log_card_sum_le_lem_2 S _ (fun l _ => (F.tensor_liouville_le_of_prod_lem Sum.inl (S l) (T l.1 l.2)
    (IsAbsSumMemPred node MatrixLinearNs2340 u θ l.1 l.2) (fun v h_step_hyp_42498 => h_step_hyp_42498 (.inl v)) (fun _ => rfl) _).trans (h _ _))
    (by rw [← hp]; exact core_arithmetic_ne_zero_lem_100 h0 _)).trans ?_
  simp

theorem log_card_sum_le_lem_40 (F : LogPlacedTensorCost Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · rw [F.matrix_linear_prop_lem_2592 S y fun u => isEmptyElim u]
    exact mul_nonneg (F.log_le_lem_16 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  · exact F.tensor_liouville_le_lem_90 (core_arithmetic_eq_lem_4396 S y).core_arithmetic_le_lem_844 (y v₀) (F.log_le_lem_16 y) fun v => F.sum_le_lem_1030 y v₀ v

theorem core_arithmetic_exists_lem_858 (F : LogPlacedTensorCost Q) (T : ConvexMeasureNs1988 B Z W V X) (y : V → Q) (c : B → Q) :
    ∃ C, 0 ≤ C ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F (T.tensorPower n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))),
    add_nonneg (mul_nonneg (F.log_le_lem_16 y) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.log_le_lem_16 _) (Real.log_natCast_nonneg _)), fun A _ _ node n => ?_⟩
  have hc : (Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) : ℝ) =
      (Fintype.card ((B → Z) × (B → W)) : ℝ) ^ n := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hs : ∀ z w, F.val (core_arithmetic_eq_lem_4396 (T.tensorPower n z w) y) ≤ n * (F.g y * ∑ v, Real.log (Fintype.card (X v))) :=
    fun z w => (log_card_sum_le_lem_40 F _ y).trans_eq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
      ring)
  convert log_card_prop_lem_4 F y node c hs using 1
  rw [hc, Real.log_pow]
  ring

omit [Fintype W] in
theorem core_arithmetic_eq_lem_2106 {F : Flat} {y : V → EuclideanPlaneR2} {node : A → B} {pos pos' : A → EuclideanPlaneR2}
    {s s' τ : ℝ} {r r' : B → ℝ} (h : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node pos s r)
    (h' : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node pos' s' r') (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ MatrixLinearNs2340 u θ h_deriv_hyp_28
  have e : Sum.elim y (fun a => (1 - τ) • pos a + τ • pos' a) =
      (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' := by
    funext p
    cases p <;> simp [← add_smul]
  rw [e]
  refine ((F.convex_measure_eq_of_convex_lem ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (by ring)).trans ?_
  simp only [smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (h _ _ _ _ h_deriv_hyp_28) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (h' _ _ _ _ h_deriv_hyp_28) h0]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
