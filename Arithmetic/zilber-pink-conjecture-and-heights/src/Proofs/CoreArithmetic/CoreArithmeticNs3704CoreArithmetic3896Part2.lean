module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart6

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem core_arithmetic_prop_lem_3896 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (n m : ℕ) :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 (T.tensorPower n) (T.tensorPower m)) (Sum.elim y y) (T.tensorPower (n + m)) y :=
  (tensor_liouville_prop_lem_174 _ _ y).trans <| TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [ConvexMeasureNs1988.tensorKronecker, PlacedTensorLiouville.tensorKronecker, ConvexMeasureNs1988.tensorPower, Fin.prod_univ_add, Fin.appendEquiv]

theorem core_arithmetic_eq_lem_6492 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : TensorLiouvilleNs146 T y (T.tensorPower 1) y :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [ConvexMeasureNs1988.tensorPower]

theorem core_arithmetic_ne_zero_lem_650 {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.tensorPower n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 h0
  exact core_arithmetic_iff_lem_264.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [ConvexMeasureNs1988.tensorPower] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : LogPlacedTensorCost P₀} (h_ne_zero_hyp_1506 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_ne_zero_hyp_1506 hG

theorem tensor_liouville_le_lem_224 {J : Type} [Fintype J] (p₀ : P₀) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → IsCoreArithmeticEqPred1020 y φ → coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ) ≠ 0 →
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ)) (core_arithmetic_eq_lem_15082 p₀ y)) ≤ n * s) :
    ∃ ψ : TensorLiouvilleExtNs (P₀ ⊕ J) B G, ψ.SchemesCurvesNs66 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.tensorPower n, y⟩, n * s)
  have hB : CoreArithmeticNs190 F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, core_arithmetic_ne_zero_lem_650 h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, core_arithmetic_prop_lem_3896 T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : TensorLiouvilleNs146 (T.tensorPower 0) y (matrix_eq_lem_1402 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [ConvexMeasureNs1988.tensorPower, matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := core_arithmetic_exists_lem_1172 F p₀ (TensorLiouvilleNs146.trans hle h1) hR
        exact hR'.trans ((F.matrix_linear_prop_lem_2592 _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, coeff_ne_zero_of_val_lem, hR'⟩ := core_arithmetic_exists_lem_1172 F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ coeff_ne_zero_of_val_lem)
  obtain ⟨ψ, hψ, hb⟩ := polynomial_rings_exists_lem_518 p₀ h_ne_zero_hyp_1506 hG hB
  exact ⟨ψ, hψ, (tensor_liouville_le_lem_220 ψ (core_arithmetic_eq_lem_6492 T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (core_arithmetic_ne_zero_lem_650 h0 1))⟩

omit h_ne_zero_hyp_1506 hG in
theorem core_arithmetic_eq_lem_17458 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    coreArithmeticDef_2140 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [coreArithmeticDef_2140, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit h_ne_zero_hyp_1506 hG in
theorem core_arithmetic_eq_lem_4598 {M' : Type} [Fintype M] [Fintype M'] (T : ConvexMeasureNs1988 B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (MatrixLinearNs2340 : B → Finset M) (h_step_hyp_23194 : B → Finset M') :
    TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 ((T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340) ((T.tensorPower m).coreArithmeticDef_88 node h_step_hyp_23194))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.tensorPower (n + m)).coreArithmeticDef_88 node fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b) (Sum.elim y pos) := by
  refine (((core_arithmetic_prop_lem_1470 _ node MatrixLinearNs2340 _).core_arithmetic_prop_lem_688.trans
    (core_arithmetic_prop_lem_1470 _ node h_step_hyp_23194 _).abs_eq_lem_612).trans
    (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => core_arithmetic_exists_of_log_surj_lem (core_arithmetic_exists_of_log_surj_lem (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (core_arithmetic_exists_of_log_surj_lem (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((core_arithmetic_prop_lem_3896 T y n m).core_arithmetic_prop_lem_688.trans
      ((((tensor_liouville_prop_lem_174 _ _ pos).trans (core_arithmetic_eq_lem_7764 node pos MatrixLinearNs2340 h_step_hyp_23194).2).abs_eq_lem_612).trans
        (core_arithmetic_prop_lem_1026 _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, core_arithmetic_eq_lem_5026, core_arithmetic_eq_lem_12196, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem tensor_liouville_le_lem_130 [Nonempty V] {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, IsCoreArithmeticPropPred92 F (T.tensorPower n) y node pos (n * s) r) :
    ∃ ψ : TensorLiouvilleExtNs P₀ B G, ψ.SchemesCurvesNs66 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have coeff_ne_zero_of_val_lem : ∀ n (M : Type) [Fintype M] (MatrixLinearNs2340 : B → Finset M), (∀ b, (MatrixLinearNs2340 b).Nonempty) →
      (T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340 ≠ 0 := fun n M _ MatrixLinearNs2340 hM =>
    (core_arithmetic_prop_lem_1026 _ _ _ (Sum.elim y pos)).matrix_linear_ne_zero_lem_18
      (core_arithmetic_ne_zero_lem_356 (core_arithmetic_ne_zero_lem_650 h0 n) (core_arithmetic_ne_zero_lem_526 node hM))
  let 𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (MatrixLinearNs2340 : B → Finset M), (∀ b, (MatrixLinearNs2340 b).Nonempty) ∧ w = (⟨_, _, _, _, (T.tensorPower n).coreArithmeticDef_88 node MatrixLinearNs2340,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (MatrixLinearNs2340 b).card)}
  have hB : CoreArithmeticNs190 F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      coeff_ne_zero_of_val_lem 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, MatrixLinearNs2340, hM, rfl⟩ _ ⟨m, M', _, h_step_hyp_23194, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b,
        fun b => (hM b).product (hM' b), rfl⟩, core_arithmetic_eq_lem_4598 T _ node _ n m MatrixLinearNs2340 h_step_hyp_23194, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (MatrixLinearNs2340 b ×ˢ h_step_hyp_23194 b).card =
          Real.log (MatrixLinearNs2340 b).card + Real.log (h_step_hyp_23194 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, MatrixLinearNs2340, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := core_arithmetic_exists_lem_1172 F p₀ hle hR
      rw [core_arithmetic_eq_lem_17458] at hne' hR'
      exact hR'.trans (h n M MatrixLinearNs2340 u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := polynomial_rings_exists_lem_518 p₀ h_ne_zero_hyp_1506 hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (MatrixLinearNs2340 : B → Finset M), (∀ b, (MatrixLinearNs2340 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (convexMeasureDef_462 node MatrixLinearNs2340) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (MatrixLinearNs2340 b).card := by
    intro n M _ MatrixLinearNs2340 hM
    have := hb _ ⟨n, M, inferInstance, MatrixLinearNs2340, hM, rfl⟩ (coeff_ne_zero_of_val_lem n M MatrixLinearNs2340 hM)
    rwa [tensor_liouville_eq_lem_710 ψ (core_arithmetic_prop_lem_1470 _ _ _ _) (core_arithmetic_prop_lem_1026 _ _ _ _),
      tensor_liouville_eq_lem_624 ψ (core_arithmetic_ne_zero_lem_650 h0 n) (core_arithmetic_ne_zero_lem_526 node hM), pow ψ] at this
  refine ⟨ψ.tensorLiouvilleDef_10 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (tensor_liouville_le_lem_6 ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (IsCoreArithmeticIffPred72 b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [IsCoreArithmeticIffPred72, hb']]
      simp [IsCoreArithmeticIffPred72]
    have := key 0 Bool (IsCoreArithmeticIffPred72 b) fun b' => by by_cases hb : b' = b <;> simp [IsCoreArithmeticIffPred72, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [TensorLiouvilleExtNs.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (tensor_liouville_le_lem_220 ψ (core_arithmetic_eq_lem_24332 node _ b)).trans this

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
