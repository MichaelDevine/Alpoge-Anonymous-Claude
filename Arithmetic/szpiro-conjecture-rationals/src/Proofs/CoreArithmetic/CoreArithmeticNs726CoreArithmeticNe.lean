module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiExtProdEq446

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M] {T : ConvexMeasureNs1988 B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem core_arithmetic_ne_zero_lem_650 (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem sum_mem_lem_348 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (x : ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) :
    (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ x = ∑ m ∈ Fintype.piFinset MatrixLinearNs2340, if ∀ a, x (.inr a) = m (node a) then
      T.abelian_heights_le_lem (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [ConvexMeasureNs1988.abelian_heights_le_lem, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) fun _ => M).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← sum_subset (subset_univ (Fintype.piFinset MatrixLinearNs2340))]
  · refine sum_congr rfl fun m hm => ?_
    rw [Fintype.mem_piFinset] at hm
    by_cases hx : ∀ a, x (.inr a) = m (node a) <;> simp [ConvexMeasureNs1988.coreArithmeticDef_88, ConvexMeasureNs1988.abelian_heights_le_lem, hm, hx]
  · intro m _ hm
    rw [Fintype.mem_piFinset] at hm
    simp [ConvexMeasureNs1988.coreArithmeticDef_88, hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem core_arithmetic_nonempty_lem_4 {node : A → B} {MatrixLinearNs2340 : B → Finset M} {u : B → Z × M → W} {θ : B → Z × M → ℚ}
    (h : (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ ≠ 0) (b : B) : (MatrixLinearNs2340 b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [sum_mem_lem_348, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty, Pi.zero_apply]

omit [Fintype W] in
theorem core_arithmetic_eq_lem_22902 (F : LogPlacedTensorCost Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G) (h : ∀ u θ, T.abelian_heights_le_lem u θ ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (T.abelian_heights_le_lem u θ) y) ≤ s) :
    IsCoreArithmeticPropPred92 F T y node pos s fun _ => G := by
  classical
  intro M _ MatrixLinearNs2340 u θ h0
  let C : (B → M) → (∀ v, X v) → ℚ := fun m => T.abelian_heights_le_lem (fun b z => u b (z, m b)) fun b z => θ b (z, m b)
  let S : Fintype.piFinset MatrixLinearNs2340 → (∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) → ℚ := fun m x =>
    if ∀ a, x (.inr a) = m.1 (node a) then C m fun v => x (.inl v) else 0
  have hsum : (T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ = ∑ m, S m := funext fun x => by
    rw [sum_mem_lem_348, Finset.sum_apply, ← sum_coe_sort]
  have h_abs_hyp_36 : ∀ m, S m ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (S m) (Sum.elim y pos)) ≤ s := fun m hm => by
    have hC : C m ≠ 0 := fun hC => hm (funext fun x => by simp [S, hC])
    refine le_trans (F.tensor_liouville_le_of_prod_lem Sum.inl (S m) (C m)
      (fun p => match p with | .inl _ => fun _ => 1 | .inr a => fun μ => if μ = m.1 (node a) then 1 else 0)
      (fun _ a => a) (fun x => ?_) _) (h _ _ hC)
    simp [S, Fintype.prod_sum_type, Fintype.prod_boole]
  have hle := F.log_card_sum_le_lem_2 S (Sum.elim y pos) h_abs_hyp_36 (hsum ▸ h0)
  rw [← hsum, Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun b _ =>
    Nat.cast_ne_zero.2 (core_arithmetic_nonempty_lem_4 h0 b).card_pos.ne'] at hle
  rw [← mul_sum]
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG ?_))
  exact sum_nonneg fun b _ => Real.log_natCast_nonneg _

open Classical in
private def IsAbsSumMemPred (node : A → B) (MatrixLinearNs2340 : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ) (z : B → Z)
    (w : B → W) : V ⊕ B → (∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ MatrixLinearNs2340 b, if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem prod_eq_of_sum_lem_28 (T : ConvexMeasureNs1988 B Z W V X) (node : A → B) (MatrixLinearNs2340 : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, IsAbsSumMemPred node MatrixLinearNs2340 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  simp only [push, sum_mem_lem_348, Fintype.prod_sum_type, IsAbsSumMemPred, prod_const_one, one_mul, prod_univ_sum,
    sum_mul, Fintype.prod_ite_zero, Sum.map_inl, Sum.map_inr, id]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hiff : ∀ (z : B → Z) (w : B → W),
      (∀ b, (∀ a, node a = b → ξ (.inr b) (.inr a) = m b) ∧ u b (z b, m b) = w b) ↔
        (∀ a, ξ (.inr (node a)) (.inr a) = m (node a)) ∧ (fun b => u b (z b, m b)) = w := fun z w => by
    rw [forall_and, funext_iff]
    exact and_congr_left' ⟨fun h a => h _ a rfl, fun h b a hab => hab ▸ h a⟩
  simp only [hiff, Fintype.sum_prod_type]
  by_cases hx : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [hx, ConvexMeasureNs1988.abelian_heights_le_lem]

theorem log_card_prop_lem_4 (F : LogPlacedTensorCost Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (core_arithmetic_eq_lem_4396 (T z w) y) ≤ s) : IsCoreArithmeticPropPred92 F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ MatrixLinearNs2340 u θ h0
  have h_step_hyp_14294 : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, matrix_linear_mem_lem_2650 X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, IsAbsSumMemPred node MatrixLinearNs2340 u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hsum : push (Sum.map id node) ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ) = ∑ l, S l := funext fun ξ => by
    rw [prod_eq_of_sum_lem_28, Finset.sum_apply]
  have h_abs_hyp_36 : ∀ l, S l ≠ 0 → F.val (core_arithmetic_eq_lem_4396 (S l) (Sum.elim y c)) ≤ s := fun l _ =>
    (F.tensor_liouville_le_of_prod_lem Sum.inl (S l) (T l.1 l.2) _ (fun v a => a (.inl v)) (fun _ => rfl) _).trans (h _ _)
  have hle := F.log_card_sum_le_lem_2 S (Sum.elim y c) h_abs_hyp_36 (hsum ▸ core_arithmetic_ne_zero_lem_100 h0 _)
  rw [← hsum, F.push', ← h_step_hyp_14294] at hle
  simpa using hle

theorem log_card_sum_le_lem_40 (F : LogPlacedTensorCost Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (core_arithmetic_eq_lem_4396 S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [F.matrix_linear_prop_lem_2592 S y fun u => hV.elim u]
  · exact F.tensor_liouville_le_lem_90 (CoreArithmeticNs444.core_arithmetic_le_lem_844 (core_arithmetic_eq_lem_4396 S y)) (y v₀) (F.log_le_lem_16 y) (F.sum_le_lem_1030 y v₀)

theorem core_arithmetic_exists_lem_858 (F : LogPlacedTensorCost Q) (T : ConvexMeasureNs1988 B Z W V X) (y : V → Q) (c : B → Q) : ∃ C, 0 ≤ C ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      IsCoreArithmeticPropPred92 F (T.tensorPower n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))), ?_, fun A _ _ node n => ?_⟩
  · exact add_nonneg (mul_nonneg (F.log_le_lem_16 _) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.log_le_lem_16 _) (Real.log_natCast_nonneg _))
  · convert log_card_prop_lem_4 F y node c fun z w => log_card_sum_le_lem_40 F (T.tensorPower n z w) y using 1
    have hcard : Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) = Fintype.card ((B → Z) × (B → W)) ^ n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm]
    simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
    ring

omit [Fintype W] in
theorem core_arithmetic_eq_lem_2106 {F : Flat} {y : V → EuclideanPlaneR2} {node : A → B} {pos pos' : A → EuclideanPlaneR2} {s s' τ : ℝ} {r r' : B → ℝ}
    (h : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node pos s r) (h' : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node pos' s' r') (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem
  have hc := (F.convex_measure_eq_of_convex_lem ((T.coreArithmeticDef_88 node MatrixLinearNs2340).abelian_heights_le_lem u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 τ)
  have h_step_hyp_14294 : (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' =
      Sum.elim y fun a => (1 - τ) • pos a + τ • pos' a := by
    funext p
    rcases p with v | a
    · simp [← add_smul]
    · simp
  have e1 := mul_le_mul_of_nonneg_left (h M MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (h' M MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem) h0
  simp only [h_step_hyp_14294, smul_eq_mul] at hc
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs726
