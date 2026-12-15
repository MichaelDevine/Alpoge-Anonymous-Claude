module

public import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmeticEqPart4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def core_arithmetic_eq_lem_15082 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem prod_eq_lem_180 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    core_arithmetic_eq_lem_15082 p₀ y v = p := by
  simp [core_arithmetic_eq_lem_15082, h]

open Classical in
theorem prod_eq_lem_226 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    coreArithmeticDef_2140 y φ S =
      coreArithmeticDef_502 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [coreArithmeticDef_2140, coreArithmeticDef_502, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem core_arithmetic_prop_lem_1864 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : IsCoreArithmeticEqPred1020 y φ)
    (S : (∀ v, X v) → ℚ) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B (coreArithmeticDef_2140 y φ S)) (Sum.inl ∘ core_arithmetic_eq_lem_15082 p₀ y) (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y := by
  classical
  rw [prod_eq_lem_226]
  refine TensorLiouvilleNs146.core_arithmetic_eq_lem_8150 (T := ConvexMeasureNs1988.coreArithmeticDef_2494 B S) (Loc.mul (Loc.sum_prod_mem_of_mvpoly_poly_lem univ fun v _ =>
    CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := y v) fun a a' b b' ha hb => ?_) (Loc.sum_prod_mem_of_mvpoly_poly_lem univ fun j _ =>
    CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases core_arithmetic_eq_lem_15176 : y v with p | j
  · simp [core_arithmetic_eq_lem_15176, ha v (by simp [core_arithmetic_eq_lem_15082, core_arithmetic_eq_lem_15176]), hb v rfl]
  · simp [core_arithmetic_eq_lem_15176]

theorem core_arithmetic_exists_lem_1318 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', IsCoreArithmeticEqPred1020 y φ ∧ Loc y' (core_arithmetic_eq_lem_15082 p₀ y) K' ∧ ∀ S, coreArithmeticDef_502 K S = coreArithmeticDef_502 K' (coreArithmeticDef_2140 y φ S) := by
  classical
  obtain ⟨s, k, primeSpectrumIdealPrimeDef, hk, hK'⟩ := hK.prod_exists_lem_2 (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.sum_prod_mem_of_mvpoly_poly_lem _ fun p _ => CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v core_arithmetic_eq_lem_15176 => hb v (prod_eq_lem_180 p₀ core_arithmetic_eq_lem_15176))
    (CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun core_arithmetic_eq_lem_15176 => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 core_arithmetic_eq_lem_15176; rw [hb v (by simp [core_arithmetic_eq_lem_15082, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [coreArithmeticDef_502, coreArithmeticDef_2140, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v core_arithmetic_eq_lem_15176 => by simp [hb₀, core_arithmetic_eq_lem_15176]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v core_arithmetic_eq_lem_15176 => by
      simp [hb₀, Sum.not_isLeft.2 core_arithmetic_eq_lem_15176]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (primeSpectrumIdealPrimeDef (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v core_arithmetic_eq_lem_15176 => by simp [hb₀, core_arithmetic_eq_lem_15176],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem core_arithmetic_exists_lem_1172 (F : LogPlacedTensorCost P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : ConvexMeasureNs1988 B Z W V X}
    {y : V → P₀ ⊕ J} (h : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, IsCoreArithmeticEqPred1020 y φ ∧ coreArithmeticDef_2140 y φ (T.abelian_heights_le_lem u θ) ≠ 0 ∧
      F.val (core_arithmetic_eq_lem_4396 R y') ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2140 y φ (T.abelian_heights_le_lem u θ)) (core_arithmetic_eq_lem_15082 p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (core_arithmetic_iff_lem_528.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [ConvexMeasureNs1988.coreArithmeticDef_2494, IsCoreArithmeticEqPred1214, core_arithmetic_eq_lem_18482] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', h_subset_hyp_216⟩ := core_arithmetic_exists_lem_1318 p₀ hK a₀ x₀
  rw [h_subset_hyp_216] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, core_arithmetic_eq_zero_lem_988]), core_arithmetic_le_lem_150 F hK' _⟩

theorem core_arithmetic_eq_lem_430 {polynomial_rings_eq_lem_2682 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, matrix_linear_mem_lem_2650 X' X p) → ℚ}
    (hφ : IsCoreArithmeticEqPred1020 (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : coreArithmeticDef_2140 (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y) φ (convexMeasureDef_624 U S) =
      convexMeasureDef_624 U (coreArithmeticDef_2140 y (fun j x => φ j (core_arithmetic_exists_of_log_surj_lem a₀ x)) S) := by
  funext x
  simp only [coreArithmeticDef_2140, convexMeasureDef_624]
  rw [sum_eq_lem_2378, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (core_arithmetic_exists_of_log_surj_lem (fun v => x (.inl v)) b) = φ j (core_arithmetic_exists_of_log_surj_lem a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [core_arithmetic_eq_lem_5026, core_arithmetic_eq_lem_12196, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem core_arithmetic_eq_lem_5976 (F : LogPlacedTensorCost P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (core_arithmetic_eq_lem_4396 (convexMeasureDef_624 S T) (Sum.elim y y')) = F.val (core_arithmetic_eq_lem_4396 S y) + F.val (core_arithmetic_eq_lem_4396 T y') := by
  exact F.tensor_liouville_eq_lem_10 (W := matrix_linear_mem_lem_2650 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem core_arithmetic_ne_zero_lem_630 (F : LogPlacedTensorCost P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {polynomial_rings_eq_lem_2682 : V' → P₀}
    {T : ConvexMeasureNs1988 B Z W V X} {y : V → P₀ ⊕ J}
    (h : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R) (Sum.inl ∘ yR) (IsCoreArithmeticIffPred76 (ConvexMeasureNs1988.coreArithmeticDef_2494 B U) T) (Sum.elim (Sum.inl ∘ polynomial_rings_eq_lem_2682) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B R') (Sum.inl ∘ core_arithmetic_eq_lem_15082 p₀ y) T y ∧
      F.val (core_arithmetic_eq_lem_4396 R yR) ≤ F.val (core_arithmetic_eq_lem_4396 U polynomial_rings_eq_lem_2682) + F.val (core_arithmetic_eq_lem_4396 R' (core_arithmetic_eq_lem_15082 p₀ y)) := by
  have h1 := h.trans (TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (T := fun z w => convexMeasureDef_624 U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := core_arithmetic_iff_lem_264.1 (h1.matrix_linear_ne_zero_lem_18 (core_arithmetic_iff_lem_528.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [convexMeasureDef_624, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := core_arithmetic_exists_lem_1172 F p₀ h1 h0
  have hc : ConvexMeasureNs1988.abelian_heights_le_lem (fun z w => convexMeasureDef_624 U (T z w)) u θ = convexMeasureDef_624 U (T.abelian_heights_le_lem u θ) := by
    funext x; simp only [ConvexMeasureNs1988.abelian_heights_le_lem, convexMeasureDef_624, mul_sum, mul_left_comm]
  rw [hc, core_arithmetic_eq_lem_430 hφ (fun v => x (.inl v))] at hE hle
  have hR : coreArithmeticDef_2140 y (fun j x' => φ j (core_arithmetic_exists_of_log_surj_lem (fun v => x (.inl v)) x')) (T.abelian_heights_le_lem u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [convexMeasureDef_624])
  refine ⟨_, hR, (core_arithmetic_prop_lem_1864 p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (TensorLiouvilleNs146.abelian_heights_le_lem u θ), ?_⟩
  rw [← core_arithmetic_eq_lem_5976 F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
