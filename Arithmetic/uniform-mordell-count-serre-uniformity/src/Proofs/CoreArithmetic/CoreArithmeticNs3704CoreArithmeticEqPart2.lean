module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def core_arithmetic_eq_lem_15082 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem prod_eq_lem_180 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : core_arithmetic_eq_lem_15082 p₀ y v = p := by
  rw [core_arithmetic_eq_lem_15082, h]; rfl

open Classical in
theorem prod_eq_lem_226 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    coreArithmeticDef_2140 y φ S = coreArithmeticDef_502 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem core_arithmetic_prop_lem_1864 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : IsCoreArithmeticEqPred1020 y φ)
    (S : (∀ v, X v) → ℚ) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B (coreArithmeticDef_2140 y φ S)) (Sum.inl ∘ core_arithmetic_eq_lem_15082 p₀ y) (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y := by
  classical
  rw [prod_eq_lem_226]
  refine TensorLiouvilleNs146.core_arithmetic_eq_lem_8150 (T := ConvexMeasureNs1988.coreArithmeticDef_2494 B S) (Loc.mul (Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun v _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y v) ?_)
    (Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun j _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine core_arithmetic_eq_lem_6280 (imp_congr_right fun core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 core_arithmetic_eq_lem_15176
  rw [hb v rfl, ha v (by rw [Function.comp, prod_eq_lem_180 p₀ hp, hp])]

theorem core_arithmetic_exists_lem_1318 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', IsCoreArithmeticEqPred1020 y φ ∧ Loc y' (core_arithmetic_eq_lem_15082 p₀ y) K' ∧ ∀ S, coreArithmeticDef_502 K S = coreArithmeticDef_502 K' (coreArithmeticDef_2140 y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.prod_exists_lem_2 (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun p _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p) fun a a' b b' ha hb => ?_)
      (Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun v _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := core_arithmetic_eq_lem_15082 p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => ha v (Sum.inl_injective core_arithmetic_eq_lem_15176)) fun v core_arithmetic_eq_lem_15176 => hb v (prod_eq_lem_180 p₀ core_arithmetic_eq_lem_15176)
  simp only [coreArithmeticDef_502, coreArithmeticDef_2140, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v core_arithmetic_eq_lem_15176 => (ite_eq_left core_arithmetic_eq_lem_15176).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun core_arithmetic_eq_lem_15176 => ite_eq_right core_arithmetic_eq_lem_15176, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v core_arithmetic_eq_lem_15176 => absurd core_arithmetic_eq_lem_15176 Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => core_arithmetic_eq_lem_15176 (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => core_arithmetic_eq_lem_15176 (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem core_arithmetic_exists_lem_1172 (F : LogPlacedTensorCost P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : ConvexMeasureNs1988 B Z W V X}
    {y : V → P₀ ⊕ J} (h : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, IsCoreArithmeticEqPred1020 y φ ∧ coreArithmeticDef_2140 y φ (T.abelian_heights_le_lem u θ) ≠ 0 ∧
      F.val (core_arithmetic_eq_lem_4396 R y') ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2140 y φ (T.abelian_heights_le_lem u θ)) (core_arithmetic_eq_lem_15082 p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 (h.matrix_linear_ne_zero_lem_18 (core_arithmetic_iff_lem_528.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (core_arithmetic_iff_lem_528.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := core_arithmetic_exists_lem_1318 p₀ hK a₀ x₀
  rw [core_arithmetic_eq_lem_18482] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (core_arithmetic_eq_lem_4396 R y')) hR).trans_le (core_arithmetic_le_lem_150 F hK' _)⟩
  rw [hR]
  exact (congrArg (coreArithmeticDef_502 K') hz).trans (core_arithmetic_eq_zero_lem_988 _)

theorem core_arithmetic_eq_lem_430 {polynomial_rings_eq_lem_2682 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, matrix_linear_mem_lem_2650 X' X p) → ℚ}
    (hφ : IsCoreArithmeticEqPred1020 (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    coreArithmeticDef_2140 (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y) φ (convexMeasureDef_624 U S) = convexMeasureDef_624 U (coreArithmeticDef_2140 y (fun j x => φ j (core_arithmetic_exists_of_log_surj_lem a₀ x)) S) := by
  classical
  funext x
  simp only [coreArithmeticDef_2140, convexMeasureDef_624, sum_eq_lem_2378, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (core_arithmetic_exists_of_log_surj_lem (fun v => x (.inl v)) b) = φ j (core_arithmetic_exists_of_log_surj_lem a₀ b) := fun j => hφ j _ _ fun v core_arithmetic_eq_lem_15176 => by
      rcases v with v | v
      exacts [absurd core_arithmetic_eq_lem_15176 Sum.inl_ne_inr, rfl]
    simp only [e, core_arithmetic_eq_lem_5026, core_arithmetic_eq_lem_12196, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem core_arithmetic_eq_lem_5976 (F : LogPlacedTensorCost P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (core_arithmetic_eq_lem_4396 (convexMeasureDef_624 S T) (Sum.elim y y')) = F.val (core_arithmetic_eq_lem_4396 S y) + F.val (core_arithmetic_eq_lem_4396 T y') :=
  F.tensor_liouville_eq_lem_10 (W := matrix_linear_mem_lem_2650 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem core_arithmetic_ne_zero_lem_630 (F : LogPlacedTensorCost P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {polynomial_rings_eq_lem_2682 : V' → P₀}
    {T : ConvexMeasureNs1988 B Z W V X} {y : V → P₀ ⊕ J}
    (h : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R) (Sum.inl ∘ yR) (IsCoreArithmeticIffPred76 (ConvexMeasureNs1988.coreArithmeticDef_2494 B U) T) (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R') (Sum.inl ∘ core_arithmetic_eq_lem_15082 p₀ y) T y ∧
      F.val (core_arithmetic_eq_lem_4396 R yR) ≤ F.val (core_arithmetic_eq_lem_4396 U polynomial_rings_eq_lem_2682) + F.val (core_arithmetic_eq_lem_4396 R' (core_arithmetic_eq_lem_15082 p₀ y)) := by
  have h' : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 (ConvexMeasureNs1988.coreArithmeticDef_2494 B U) T) (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y)
      (fun z w => convexMeasureDef_624 U (T z w) : ConvexMeasureNs1988 B Z W _ _) (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y) :=
    TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, coeff_ne_zero_of_val_lem, hle⟩ := core_arithmetic_exists_lem_1172 F p₀ (h.trans h') h0
  have hc : ConvexMeasureNs1988.abelian_heights_le_lem (fun z w => convexMeasureDef_624 U (T z w) : ConvexMeasureNs1988 B Z W _ _) u θ = convexMeasureDef_624 U (T.abelian_heights_le_lem u θ) := by
    funext x
    simp only [ConvexMeasureNs1988.abelian_heights_le_lem, convexMeasureDef_624, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
  rw [hc, core_arithmetic_eq_lem_430 hφ fun v => x₀ (.inl v)] at coeff_ne_zero_of_val_lem hle
  have hU : U ≠ 0 := fun hz => coeff_ne_zero_of_val_lem (by funext x; simp [convexMeasureDef_624, hz])
  have hR' : coreArithmeticDef_2140 y (fun j x => φ j (core_arithmetic_exists_of_log_surj_lem (fun v => x₀ (.inl v)) x)) (T.abelian_heights_le_lem u θ) ≠ 0 :=
    fun hz => coeff_ne_zero_of_val_lem (by funext x; simp [convexMeasureDef_624, hz])
  refine ⟨_, hR', (core_arithmetic_prop_lem_1864 p₀ (fun j x x' H => hφ j _ _ fun v core_arithmetic_eq_lem_15176 => ?_) _).trans (TensorLiouvilleNs146.abelian_heights_le_lem u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v core_arithmetic_eq_lem_15176]
  · rw [← core_arithmetic_eq_lem_5976 F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (core_arithmetic_eq_lem_4396 _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
