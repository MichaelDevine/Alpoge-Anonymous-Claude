module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704ConvexMeasureNs4
public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def IsCoreArithmeticEqPred10 (B J : Type) (R : CoreArithmeticNs444 P₀) : ConvexMeasureNs4 (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T, Sum.inl ∘ R.y⟩

structure CoreArithmeticNs190 (F : LogPlacedTensorCost P₀) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : CoreArithmeticNs444 P₀, R.T ≠ 0 → (IsCoreArithmeticEqPred10 B J R).Le w.1 → F.val R ≤ w.2

def val_prod_le_lem (F : LogPlacedTensorCost P₀) (G : ℝ) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : CoreArithmeticNs444 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (IsCoreArithmeticEqPred10 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def polynomial_rings_exists_lem_6 (F : LogPlacedTensorCost P₀) (G : ℝ) (𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : ℝ := sSup (val_prod_le_lem F G 𝒲 U)

theorem sum_mem_lem_204 {V : Type} {X : V → Type} (T : ConvexMeasureNs1988 B Unit Unit V X) : T = ConvexMeasureNs1988.coreArithmeticDef_2494 B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem sum_mem_lem_1640 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → ConvexMeasureNs1988 B Z W V X) (U : ConvexMeasureNs1988 B Z' W' V' X') : IsCoreArithmeticIffPred76 (∑ i ∈ s, T i) U = ∑ i ∈ s, IsCoreArithmeticIffPred76 (T i) U := by
  funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Finset.sum_apply, sum_mul]

theorem core_arithmetic_eq_lem_2866 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : ConvexMeasureNs1988 B Z W V X)
    (U : ConvexMeasureNs1988 B Z' W' V' X') : IsCoreArithmeticIffPred76 (S + T) U = IsCoreArithmeticIffPred76 S U + IsCoreArithmeticIffPred76 T U := by
  funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Pi.add_apply, add_mul]

variable {F : LogPlacedTensorCost P₀} {𝒲 : Set (ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (h_ne_zero_hyp_1506 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (h_step_hyp_14136 : CoreArithmeticNs190 F 𝒲)

theorem exp_ne_zero_lem_6 (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : 0 ≤ polynomial_rings_exists_lem_6 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem abelian_heights_le_lem_1134 {U : ConvexMeasureNs4 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : CoreArithmeticNs444 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (IsCoreArithmeticEqPred10 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : polynomial_rings_exists_lem_6 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136

theorem core_arithmetic_eq_lem_12554 (U : ConvexMeasureNs4 (P₀ ⊕ J) B) : BddAbove (val_prod_le_lem F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T) (Sum.inl ∘ R.y) (IsCoreArithmeticIffPred76 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [sum_eq_lem_1278 U.T, sum_mem_lem_1640] at H'
  obtain ⟨S, hS, H'⟩ := H'.sum_mem_lem_1864
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.log_card_sum_le_lem_2 (fun i => S i default default) R.y (s := w.2) (fun i hi => h_step_hyp_14136.bound w hw
    (core_arithmetic_eq_lem_4396 (S i default default) R.y) hi (ConvexMeasureNs4.Le.trans (T := U.linear_recurrence_eq_of_computable_lem (wittSubspaceDef_20 i _) * w.1) (by
      have := H' i
      rwa [sum_mem_lem_204 (S i)] at this) (((U.core_arithmetic_ne_zero_lem_636 i _).core_arithmetic_eq_lem_72 _).trans w.1.core_arithmetic_eq_lem_14164))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ h_ne_zero_hyp_1506]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem exp_le_lem_422 {U : ConvexMeasureNs4 (P₀ ⊕ J) B} (R : CoreArithmeticNs444 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (IsCoreArithmeticEqPred10 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ polynomial_rings_exists_lem_6 F G 𝒲 U :=
  le_csSup (core_arithmetic_eq_lem_12554 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 U) ⟨R, w, hw, h0, H, rfl⟩

theorem core_arithmetic_prop_lem_2632 : CoreArithmeticNs206 (polynomial_rings_exists_lem_6 F G 𝒲) where
  nonneg := exp_ne_zero_lem_6
  mono S T h := abelian_heights_le_lem_1134 (exp_ne_zero_lem_6 T) fun R w hw h0 H => exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 R hw h0 (H.trans (h.core_arithmetic_eq_lem_72 _))
  add S T T' := by
    refine abelian_heights_le_lem_1134 (add_nonneg (exp_ne_zero_lem_6 _) (exp_ne_zero_lem_6 _)) fun R w hw h0 H => ?_
    have H' : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R.T) (Sum.inl ∘ R.y) (IsCoreArithmeticIffPred76 (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [core_arithmetic_eq_lem_2866] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.core_arithmetic_exists_lem_802
    rw [sum_mem_lem_204 R₁] at H₁
    rw [sum_mem_lem_204 R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T) (core_arithmetic_eq_lem_4396 (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (U := S.linear_recurrence_eq_of_computable_lem T') (core_arithmetic_eq_lem_4396 (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (core_arithmetic_eq_lem_4396 (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (core_arithmetic_eq_lem_4396 T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (exp_ne_zero_lem_6 _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (exp_ne_zero_lem_6 _)
    have := mul_le_mul_of_nonneg_right (F.exp_le_lem_486 _ _ R.y (hG _ _) h_ne_zero_hyp_1506 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem core_arithmetic_eq_lem_12012 : polynomial_rings_exists_lem_6 F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (abelian_heights_le_lem_1134 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h_step_hyp_14136.bound w hw R h0 (H.trans w.1.core_arithmetic_eq_lem_14164)]) h_ne_zero_hyp_1506.le
  · obtain ⟨w, hw, h0, hs⟩ := h_step_hyp_14136.one
    have H := (ConvexMeasureNs4.matrix_linear_le_lem_14 h0).trans w.1.core_arithmetic_eq_lem_8512
    refine le_trans ?_ (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (core_arithmetic_eq_lem_4396 (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (TensorLiouvilleNs146.trans
        (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.tensor_liouville_le_lem_6 _) h_ne_zero_hyp_1506.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) h_ne_zero_hyp_1506.le))

theorem exp_le_lem_450 (A : CoreArithmeticNs444 P₀) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    polynomial_rings_exists_lem_6 F G 𝒲 (IsCoreArithmeticEqPred10 B J A * U) ≤ Real.exp (F.val A / G) * polynomial_rings_exists_lem_6 F G 𝒲 U := by
  refine abelian_heights_le_lem_1134 (mul_nonneg (Real.exp_pos _).le (exp_ne_zero_lem_6 _)) fun R w hw h0 H => ?_
  obtain ⟨R', h_deriv_hyp_28, H', hle⟩ := core_arithmetic_ne_zero_lem_630 F p₀ (H.trans (ConvexMeasureNs4.core_arithmetic_eq_lem_5676 ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 (core_arithmetic_eq_lem_4396 R' _) hw h_deriv_hyp_28 H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle h_ne_zero_hyp_1506.le)) (Real.exp_pos _).le

theorem exp_le_lem_292 (A : CoreArithmeticNs444 P₀) (hA : A.T ≠ 0) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * polynomial_rings_exists_lem_6 F G 𝒲 U ≤ polynomial_rings_exists_lem_6 F G 𝒲 (IsCoreArithmeticEqPred10 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine abelian_heights_le_lem_1134 (div_nonneg (exp_ne_zero_lem_6 _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (IsCoreArithmeticEqPred10 B J (core_arithmetic_eq_lem_4396 (convexMeasureDef_624 A.T R.T) (Sum.elim A.y R.y))).Le (IsCoreArithmeticEqPred10 B J A * IsCoreArithmeticEqPred10 B J R) :=
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 _ hw (core_arithmetic_ne_zero_lem_74 hA h0) (H'.trans ((H.polynomial_rings_eq_lem_82 _).trans (ConvexMeasureNs4.abs_lt_lem_324 ..)))
  rwa [core_arithmetic_eq_lem_5976 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem exp_le_lem_92 {w} (hw : w ∈ 𝒲) (U : ConvexMeasureNs4 (P₀ ⊕ J) B) :
    polynomial_rings_exists_lem_6 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * polynomial_rings_exists_lem_6 F G 𝒲 U := by
  refine abelian_heights_le_lem_1134 (mul_nonneg (Real.exp_pos _).le (exp_ne_zero_lem_6 _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := h_step_hyp_14136.mul w hw w' hw'
  have := exp_le_lem_422 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 R hw'' h0
    (H.trans ((ConvexMeasureNs4.core_arithmetic_eq_lem_5676 ..).trans ((ConvexMeasureNs4.core_arithmetic_eq_lem_9008 ..).trans (H'.polynomial_rings_eq_lem_82 U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) h_ne_zero_hyp_1506.le))
    (Real.exp_pos _).le

theorem polynomial_rings_exists_lem_518 : ∃ ψ : TensorLiouvilleExtNs (P₀ ⊕ J) B G, ψ.SchemesCurvesNs66 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := core_arithmetic_prop_lem_2632 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136
  have h1 : ∀ U, polynomial_rings_exists_lem_6 F G 𝒲 (1 * U) = polynomial_rings_exists_lem_6 F G 𝒲 U := fun U => hm.congr U.core_arithmetic_eq_lem_14164 U.core_arithmetic_eq_lem_8512
  let R : Set (ℝ × ConvexMeasureNs4 (P₀ ⊕ J) B × ℝ × ConvexMeasureNs4 (P₀ ⊕ J) B) := {r |
    (∃ A : CoreArithmeticNs444 P₀, r = (1, IsCoreArithmeticEqPred10 B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : CoreArithmeticNs444 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, IsCoreArithmeticEqPred10 B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, artinGaloisDef_1108⟩ := (matrix_linear_le_lem_2090.core_arithmetic_prop_lem_2 R).sumDef_10 (f := polynomial_rings_exists_lem_6 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [exp_le_lem_450 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 A U, exp_le_lem_292 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 A hA U, exp_le_lem_92 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136 hw U]⟩
    (core_arithmetic_eq_lem_12012 p₀ h_ne_zero_hyp_1506 hG h_step_hyp_14136)
  obtain ⟨ψ, hψ⟩ := log_ne_zero_lem_2 h_ne_zero_hyp_1506 hg g1 artinGaloisDef_1108
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, core_arithmetic_eq_zero_lem_476, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨core_arithmetic_eq_lem_4396 T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨core_arithmetic_eq_lem_4396 T y, h0, rfl⟩)) 1
    simp only [artinGaloisDef_1108, g1, one_mul, mul_one] at a b
    refine (hψ (IsCoreArithmeticEqPred10 B J (core_arithmetic_eq_lem_4396 T y)) (core_arithmetic_iff_lem_528.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ h_ne_zero_hyp_1506.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [artinGaloisDef_1108, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ CoreArithmeticNs206.mono hg _ _ (ConvexMeasureNs4.matrix_linear_le_lem_14 h0))
    rw [hψ _ h0, ← le_div_iff₀' h_ne_zero_hyp_1506, Real.log_le_iff_le_exp hp]
    exact a

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
