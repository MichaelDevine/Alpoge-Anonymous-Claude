module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704ConvexMeasureNs4Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart5

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def IsCoreArithmeticEqPred10 (B J : Type) (R : CoreArithmeticNs444 P₀) : ConvexMeasureNs4 (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T, Sum.inl ∘ R.y⟩

structure CoreArithmeticNs190 (F : LogPlacedTensorCost P₀) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : CoreArithmeticNs444 P₀, R.T ≠ 0 → (IsCoreArithmeticEqPred10 B J R).Le w.1 → F.val R ≤ w.2

def val_prod_le_lem (F : LogPlacedTensorCost P₀) (G : ℝ) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : CoreArithmeticNs444 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (IsCoreArithmeticEqPred10 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def polynomial_rings_exists_lem_6 (F : LogPlacedTensorCost P₀) (G : ℝ) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : ℝ :=
  sSup (val_prod_le_lem F G 𝒲 U)

theorem sum_mem_lem_204 {V : Type} {X : V → Type} (T : ConvexMeasureNs1988 B Unit Unit V X) :
    T = ConvexMeasureNs1988.coreArithmeticDef_2494 B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem sum_mem_lem_1640 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → ConvexMeasureNs1988 B Z W V X) (U : ConvexMeasureNs1988 B Z' W' V' X') :
    IsCoreArithmeticIffPred76 (∑ i ∈ s, T i) U = ∑ i ∈ s, IsCoreArithmeticIffPred76 (T i) U := by
  funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Finset.sum_apply, sum_mul]

theorem core_arithmetic_eq_lem_2866 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : ConvexMeasureNs1988 B Z W V X)
    (U : ConvexMeasureNs1988 B Z' W' V' X') : IsCoreArithmeticIffPred76 (S + T) U = IsCoreArithmeticIffPred76 S U + IsCoreArithmeticIffPred76 T U := by
  funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Pi.add_apply, add_mul]

variable {F : LogPlacedTensorCost P₀} {𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_ne_zero_hyp_1506 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_step_hyp_14136 : CoreArithmeticNs190 F 𝒲)

theorem exp_ne_zero_lem_6 (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : 0 ≤ polynomial_rings_exists_lem_6 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem abelian_heights_le_lem_1134 {U : ConvexMeasureNs4 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : CoreArithmeticNs444 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (IsCoreArithmeticEqPred10 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    polynomial_rings_exists_lem_6 F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136

theorem core_arithmetic_eq_lem_12554 (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : BddAbove (val_prod_le_lem F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T) (Sum.inl ∘ R.y) (IsCoreArithmeticIffPred76 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [sum_eq_lem_1278 U.T, sum_mem_lem_1640] at H'
  obtain ⟨R', hR, hR'⟩ := TensorLiouvilleNs146.sum_mem_lem_1864 _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [ConvexMeasureNs1988.coreArithmeticDef_2494, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.log_card_sum_le_lem_2 (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [sum_mem_lem_204 (R' i)] at h
      exact h_step_hyp_14136.bound w hw _ hi
        ((show (IsCoreArithmeticEqPred10 B J (core_arithmetic_eq_lem_4396 _ R.y)).Le (U.linear_recurrence_eq_of_computable_lem (wittSubspaceDef_20 i _) * w.1) from h).trans
        (((U.core_arithmetic_ne_zero_lem_636 i _).core_arithmetic_eq_lem_72 _).trans (ConvexMeasureNs4.core_arithmetic_eq_lem_14164 _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_ne_zero_hyp_1506]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem exp_le_lem_422 {U : ConvexMeasureNs4 (P₀ ⊕ J) B} (R : CoreArithmeticNs444 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (IsCoreArithmeticEqPred10 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ polynomial_rings_exists_lem_6 F G 𝒲 U :=
  le_csSup (core_arithmetic_eq_lem_12554 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 U) ⟨R, w, hw, h0, H, rfl⟩

theorem core_arithmetic_prop_lem_2632 : CoreArithmeticNs206 (polynomial_rings_exists_lem_6 F G 𝒲) where
  nonneg := exp_ne_zero_lem_6
  mono S T h := abelian_heights_le_lem_1134 (exp_ne_zero_lem_6 _) fun R w hw h0 H =>
    exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 R hw h0 (H.trans (h.core_arithmetic_eq_lem_72 w.1))
  add S T T' := abelian_heights_le_lem_1134 (add_nonneg (exp_ne_zero_lem_6 _) (exp_ne_zero_lem_6 _)) fun R w hw h0 H => by
    have H' : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T) (Sum.inl ∘ R.y) (IsCoreArithmeticIffPred76 T w.1.T + IsCoreArithmeticIffPred76 T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← core_arithmetic_eq_lem_2866]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := TensorLiouvilleNs146.core_arithmetic_exists_lem_802 H'
    rw [sum_mem_lem_204 R₁] at h₁; rw [sum_mem_lem_204 R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (exp_ne_zero_lem_6 _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (exp_ne_zero_lem_6 _))
    have h := F.exp_le_lem_486 _ _ R.y (hG _ R.y) h_ne_zero_hyp_1506 e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T) (core_arithmetic_eq_lem_4396 _ R.y) hw e₁ h₁)
      (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T') (core_arithmetic_eq_lem_4396 _ R.y) hw e₂ h₂)))

theorem core_arithmetic_eq_lem_12012 : polynomial_rings_exists_lem_6 F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (abelian_heights_le_lem_1134 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ h_ne_zero_hyp_1506, zero_mul]
    linarith [h_step_hyp_14136.bound w hw R h0 (H.trans (ConvexMeasureNs4.core_arithmetic_eq_lem_14164 _))]
  obtain ⟨w, hw, h0, h2⟩ := h_step_hyp_14136.one
  let R := core_arithmetic_eq_lem_4396 (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (IsCoreArithmeticEqPred10 B J R).Le (1 * w.1) :=
    (show (IsCoreArithmeticEqPred10 B J R).Le 1 from tensor_liouville_prop_lem_146 (matrix_eq_lem_1402 B 1) Empty.elim _ default default
      fun e => e.elim).trans ((ConvexMeasureNs4.matrix_linear_le_lem_14 h0).trans (ConvexMeasureNs4.core_arithmetic_eq_lem_8512 w.1))
  refine le_trans ?_
    (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.tensor_liouville_le_lem_6 _) h_ne_zero_hyp_1506.le))
    (Real.one_le_exp (div_nonneg (by linarith) h_ne_zero_hyp_1506.le))

theorem exp_le_lem_450 (A : CoreArithmeticNs444 P₀) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    polynomial_rings_exists_lem_6 F G 𝒲 (IsCoreArithmeticEqPred10 B J A * U) ≤ Real.exp (F.val A / G) * polynomial_rings_exists_lem_6 F G 𝒲 U :=
  abelian_heights_le_lem_1134 (mul_nonneg (Real.exp_nonneg _) (exp_ne_zero_lem_6 _)) fun R w hw h0 H => by
    obtain ⟨R', h_deriv_hyp_28, hR', hle⟩ := core_arithmetic_ne_zero_lem_630 F p₀ (H.trans (ConvexMeasureNs4.core_arithmetic_eq_lem_5676 _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_ne_zero_hyp_1506.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := U) _ hw h_deriv_hyp_28 hR') (Real.exp_nonneg _)))

theorem exp_le_lem_292 (A : CoreArithmeticNs444 P₀) (hA : A.T ≠ 0) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * polynomial_rings_exists_lem_6 F G 𝒲 U ≤ polynomial_rings_exists_lem_6 F G 𝒲 (IsCoreArithmeticEqPred10 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine abelian_heights_le_lem_1134 (div_nonneg (exp_ne_zero_lem_6 _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have h_step_hyp_44610 : (IsCoreArithmeticEqPred10 B J (core_arithmetic_eq_lem_4396 (convexMeasureDef_624 A.T R.T) (Sum.elim A.y R.y))).Le (IsCoreArithmeticEqPred10 B J A * IsCoreArithmeticEqPred10 B J R) :=
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := IsCoreArithmeticEqPred10 B J A * U) _ hw (core_arithmetic_ne_zero_lem_74 hA h0)
    (h_step_hyp_44610.trans ((H.polynomial_rings_eq_lem_82 _).trans (ConvexMeasureNs4.abs_lt_lem_324 _ _ _)))
  rwa [core_arithmetic_eq_lem_5976 F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem exp_le_lem_92 {w} (hw : w ∈ 𝒲) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    polynomial_rings_exists_lem_6 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * polynomial_rings_exists_lem_6 F G 𝒲 U :=
  abelian_heights_le_lem_1134 (mul_nonneg (Real.exp_nonneg _) (exp_ne_zero_lem_6 _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := h_step_hyp_14136.mul w hw w' hw'
    have h := exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 R hw'' h0
      (((H.trans (ConvexMeasureNs4.core_arithmetic_eq_lem_5676 _ _ _)).trans (ConvexMeasureNs4.core_arithmetic_eq_lem_9008 _ _ _)).trans (hle.polynomial_rings_eq_lem_82 U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) h_ne_zero_hyp_1506.le
    rw [add_div] at this
    linarith

theorem polynomial_rings_exists_lem_518 : ∃ ψ : TensorLiouvilleExtNs (P₀ ⊕ J) B G, ψ.SchemesCurvesNs66 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := core_arithmetic_prop_lem_2632 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136
  obtain ⟨g, ⟨hg, hR⟩, g1, artinGaloisDef_1108⟩ := (matrix_linear_le_lem_2090.core_arithmetic_prop_lem_2 {r |
      (∃ A : CoreArithmeticNs444 P₀, r = (1, IsCoreArithmeticEqPred10 B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : CoreArithmeticNs444 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, IsCoreArithmeticEqPred10 B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).sumDef_10 (f := polynomial_rings_exists_lem_6 F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (ConvexMeasureNs4.core_arithmetic_eq_lem_14164 _) (ConvexMeasureNs4.core_arithmetic_eq_lem_8512 _)]
    exacts [exp_le_lem_450 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 A U, exp_le_lem_292 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 A hA U,
      exp_le_lem_92 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 hw U]⟩ (core_arithmetic_eq_lem_12012 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136)
  obtain ⟨ψ, hψ⟩ := log_ne_zero_lem_2 h_ne_zero_hyp_1506 hg g1 artinGaloisDef_1108
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [core_arithmetic_eq_zero_lem_476, ψ.zero, F.zero]
    have mvpoly_poly_ideal_exists_lem_42 := hR _ (Or.inl ⟨core_arithmetic_eq_lem_4396 T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨core_arithmetic_eq_lem_4396 T y, hT, rfl⟩)) 1
    simp only [artinGaloisDef_1108, g1, one_mul, mul_one] at mvpoly_poly_ideal_exists_lem_42 hlo
    refine (hψ (IsCoreArithmeticEqPred10 B J (core_arithmetic_eq_lem_4396 T y)) (core_arithmetic_iff_lem_528.2 hT)).trans ?_
    rw [le_antisymm mvpoly_poly_ideal_exists_lem_42 hlo, Real.log_exp, mul_div_cancel₀ _ h_ne_zero_hyp_1506.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [artinGaloisDef_1108, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' h_ne_zero_hyp_1506, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (ConvexMeasureNs4.matrix_linear_le_lem_14 hT)))]
    exact h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
