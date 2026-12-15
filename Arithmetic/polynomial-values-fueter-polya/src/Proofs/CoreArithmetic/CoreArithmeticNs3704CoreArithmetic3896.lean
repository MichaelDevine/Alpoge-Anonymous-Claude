module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem core_arithmetic_prop_lem_3896 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (n m : ℕ) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 (T.tensorPower n) (T.tensorPower m)) (Sum.elim y y) (T.tensorPower (n + m)) y :=
  (tensor_liouville_prop_lem_174 ..).trans <| TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [ConvexMeasureNs1988.tensorKronecker, tensorKronecker, ConvexMeasureNs1988.tensorPower, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem core_arithmetic_eq_lem_6492 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : TensorLiouvilleNs146 T y (T.tensorPower 1) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (CoreArithmeticClosureNs.matrix_linear_prop_of_mvpoly_poly_lem (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [ConvexMeasureNs1988.tensorPower]

theorem core_arithmetic_ne_zero_lem_650 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 :=
  sum_ne_zero_lem_2 (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : LogPlacedTensorCost P₀} (h_ne_zero_hyp_1506 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_ne_zero_hyp_1506 hG

theorem tensor_liouville_le_lem_224 {J : Type} [Fintype J] (p₀ : P₀) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → IsCoreArithmeticEqPred1020 y φ → coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ) ≠ 0 →
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ)) (core_arithmetic_eq_lem_15082 p₀ y)) ≤ n * s) :
    ∃ ψ : TensorLiouvilleExtNs (P₀ ⊕ J) B G, ψ.SchemesCurvesNs66 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.tensorPower n, y⟩, n * s)
  have b : CoreArithmeticNs190 F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, core_arithmetic_ne_zero_lem_650 h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, core_arithmetic_prop_lem_3896 T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : TensorLiouvilleNs146 (T.tensorPower 0) y (matrix_eq_lem_1402 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [ConvexMeasureNs1988.tensorPower, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494]
        obtain ⟨u, θ, φ, -, -, hle⟩ := core_arithmetic_exists_lem_1172 F p₀ (TensorLiouvilleNs146.trans H e) hR
        rw [F.matrix_linear_prop_lem_2592 (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, coeff_ne_zero_of_val_lem, hle⟩ := core_arithmetic_exists_lem_1172 F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ coeff_ne_zero_of_val_lem)
  obtain ⟨ψ, hψ, hb⟩ := polynomial_rings_exists_lem_518 p₀ h_ne_zero_hyp_1506 hG b
  exact ⟨ψ, hψ, (tensor_liouville_le_lem_220 ψ (core_arithmetic_eq_lem_6492 T y)).trans ((hb _ ⟨1, rfl⟩ (core_arithmetic_ne_zero_lem_650 h0 1)).trans_eq (by simp [o]))⟩

omit h_ne_zero_hyp_1506 hG in
theorem core_arithmetic_eq_lem_17458 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    coreArithmeticDef_2140 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [coreArithmeticDef_2140, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit h_ne_zero_hyp_1506 hG in
theorem core_arithmetic_eq_lem_4598 {M' : Type} [Fintype M] [Fintype M'] (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (MatrixLinearNs2340 : B → Finset M) (h_step_hyp_23194 : B → Finset M') :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 ((T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340) ((T.tensorPower m).coreArithmeticDef_88 node h_step_hyp_23194)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.tensorPower (n + m)).coreArithmeticDef_88 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) (Sum.elim y pos) := by
  refine ((core_arithmetic_prop_lem_1470 ..).core_arithmetic_prop_lem_688.trans (core_arithmetic_prop_lem_1470 ..).abs_eq_lem_612).trans (TensorLiouvilleNs146.trans ?_ (core_arithmetic_prop_lem_1026 ..))
  refine TensorLiouvilleNs146.trans ?_ ((core_arithmetic_prop_lem_3896 T y n m).core_arithmetic_prop_lem_688.trans
    ((tensor_liouville_prop_lem_174 ..).trans (core_arithmetic_eq_lem_7764 node pos MatrixLinearNs2340 h_step_hyp_23194).2).abs_eq_lem_612)
  refine TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => core_arithmetic_exists_of_log_surj_lem (core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem tensor_liouville_le_lem_130 [Nonempty V] {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, IsCoreArithmeticPropPred92 F (T.tensorPower n) y node pos (n * s) r) :
    ∃ ψ : TensorLiouvilleExtNs P₀ B G, ψ.SchemesCurvesNs66 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (MatrixLinearNs2340 : B → Finset M), ConvexMeasureNs4 (P₀ ⊕ Empty) B × ℝ := fun n M _ MatrixLinearNs2340 =>
    (⟨_, _, _, _, (T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340, y'⟩, n * s + ∑ b, r b * Real.log (MatrixLinearNs2340 b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {MatrixLinearNs2340 : B → Finset M}, (∀ b, (MatrixLinearNs2340 b).Nonempty) →
      (T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340 ≠ 0 := fun n M _ MatrixLinearNs2340 hM =>
    (core_arithmetic_prop_lem_1026 _ node MatrixLinearNs2340 y').matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_356 (core_arithmetic_ne_zero_lem_650 h0 n) (core_arithmetic_ne_zero_lem_526 node hM))
  have b : CoreArithmeticNs190 F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (MatrixLinearNs2340 : B → Finset M),
      (∀ b, (MatrixLinearNs2340 b).Nonempty) ∧ w = o n M MatrixLinearNs2340} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, MatrixLinearNs2340, hM, rfl⟩ _ ⟨m, M', _, h_step_hyp_23194, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        core_arithmetic_eq_lem_4598 T _ node _ n m MatrixLinearNs2340 h_step_hyp_23194, le_of_eq ?_⟩
      have e : ∀ b, Real.log (MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b).card = Real.log (MatrixLinearNs2340 b).card + Real.log (h_step_hyp_23194 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, MatrixLinearNs2340, hM, rfl⟩ R hR H
      have H' : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T) (Sum.inl ∘ R.y) ((T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, coeff_ne_zero_of_val_lem, hle⟩ := core_arithmetic_exists_lem_1172 F p₀ H' hR
      rw [core_arithmetic_eq_lem_17458] at coeff_ne_zero_of_val_lem hle
      exact hle.trans (h n M MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem)
  obtain ⟨ψ, hψ, hb⟩ := polynomial_rings_exists_lem_518 p₀ h_ne_zero_hyp_1506 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {MatrixLinearNs2340 : B → Finset M}, (∀ b, (MatrixLinearNs2340 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (MatrixLinearNs2340 b).card := fun n M _ MatrixLinearNs2340 hM => by
    rw [← pow, ← tensor_liouville_eq_lem_624 ψ (core_arithmetic_ne_zero_lem_650 h0 n) (core_arithmetic_ne_zero_lem_526 node hM)]
    exact (tensor_liouville_le_lem_220 ψ (core_arithmetic_prop_lem_1026 ..)).trans (hb _ ⟨n, M, _, MatrixLinearNs2340, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.tensorLiouvilleDef_10 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (MatrixLinearNs2340 := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := tensor_liouville_le_lem_6 ψ (convexMeasureDef_462 node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (MatrixLinearNs2340 := IsCoreArithmeticIffPred72 b) fun b' => ⟨false, by unfold IsCoreArithmeticIffPred72; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [IsCoreArithmeticIffPred72, hb]) (by simp)] at this
    rw [TensorLiouvilleExtNs.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (tensor_liouville_le_lem_220 ψ (core_arithmetic_eq_lem_24332 node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [IsCoreArithmeticIffPred72]))

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
