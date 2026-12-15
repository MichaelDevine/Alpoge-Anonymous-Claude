module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3704ClosureCoreArithmeticClosure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def core_arithmetic_exists_of_log_surj_lem (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, matrix_linear_mem_lem_2650 X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem core_arithmetic_eq_lem_5026 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : core_arithmetic_exists_of_log_surj_lem a b (.inl v) = a v := rfl
@[simp] theorem core_arithmetic_eq_lem_12196 (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : core_arithmetic_exists_of_log_surj_lem a b (.inr v) = b v := rfl

def IsConvexMeasureIffPred10 (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, matrix_linear_mem_lem_2650 X X' p where
  toFun a := core_arithmetic_exists_of_log_surj_lem a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_eq_lem_2378 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V']
    [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, matrix_linear_mem_lem_2650 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (core_arithmetic_exists_of_log_surj_lem a b) := by
  rw [← (IsConvexMeasureIffPred10 X X').sum_comp, Fintype.sum_prod_type]; rfl

def convexMeasureDef_624 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, matrix_linear_mem_lem_2650 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def IsCoreArithmeticIffPred76 (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V' X') : ConvexMeasureNs1988 B (Z × Z') (W × W') (V ⊕ V') (matrix_linear_mem_lem_2650 X X') :=
  fun z w => convexMeasureDef_624 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem core_arithmetic_iff_lem_264 {T : ConvexMeasureNs1988 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [Function.ne_iff, Pi.zero_apply]

theorem core_arithmetic_ne_zero_lem_74 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) : convexMeasureDef_624 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨core_arithmetic_exists_of_log_surj_lem a b, mul_ne_zero ha hb⟩

theorem core_arithmetic_ne_zero_lem_356 {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) : IsCoreArithmeticIffPred76 S T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := core_arithmetic_iff_lem_264.1 hS
  obtain ⟨z', w', b, hb⟩ := core_arithmetic_iff_lem_264.1 hT
  exact core_arithmetic_iff_lem_264.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), core_arithmetic_exists_of_log_surj_lem a b, mul_ne_zero ha hb⟩

theorem core_arithmetic_iff_lem_528 {T : (∀ v, X v) → ℚ} : ConvexMeasureNs1988.coreArithmeticDef_2494 B T ≠ 0 ↔ T ≠ 0 := by
  rw [core_arithmetic_iff_lem_264, Function.ne_iff]
  exact ⟨fun ⟨_, _, x, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨default, default, x, h⟩⟩

theorem core_arithmetic_eq_zero_lem_476 : ConvexMeasureNs1988.coreArithmeticDef_2494 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def coreArithmeticDef_1650 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    ConvexMeasureNs1988 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem core_arithmetic_prop_lem_2244 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    (coreArithmeticDef_1650 f κ c T).CoreArithmeticNs24 T := ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem core_arithmetic_iff_lem_448 {S : ConvexMeasureNs1988 B Z'' W' V X} {T : ConvexMeasureNs1988 B Z W V X} : S.CoreArithmeticNs24 T ↔ ∃ f κ c, S = coreArithmeticDef_1650 f κ c T :=
  ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext fun z => funext fun w => funext (h z w)⟩,
    fun ⟨f, κ, c, h⟩ => h ▸ core_arithmetic_prop_lem_2244 f κ c T⟩

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_17504 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ) (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f' κ' c' (coreArithmeticDef_1650 f κ c T) = coreArithmeticDef_1650 (fun b z => f' b (f b z)) (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  classical
  funext h_step_hyp_54474 w'' x
  have pull : ∀ (p : Prop) [Decidable p] (H : (B → Z) → ℚ),
      (if p then ∑ z, H z else 0) = ∑ z, if p then H z else 0 := fun p _ H => by split_ifs <;> simp
  simp only [coreArithmeticDef_1650, mul_sum, pull]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => f b (z b)) (fun z' _ hz => ?_) (by simp)]
  · simp only [implies_true, ite_true, prod_mul_distrib, mul_assoc]
  · have : ¬∀ b, f b (z b) = z' b := fun h => hz (funext h).symm
    simp [this]

omit [Fintype Z''] in
theorem prod_eq_lem_96 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) (z w x) :
    coreArithmeticDef_1650 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  classical
  simp only [coreArithmeticDef_1650, Equiv.symm_apply_eq, ← funext_iff]
  simp

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_12788 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (S T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c (S + T) = coreArithmeticDef_1650 f κ c S + coreArithmeticDef_1650 f κ c T := by
  funext z w x
  simp only [coreArithmeticDef_1650, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem core_arithmetic_eq_zero_lem_900 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    coreArithmeticDef_1650 f κ c (0 : ConvexMeasureNs1988 B Z W V X) = 0 := by
  funext z w x; simp [coreArithmeticDef_1650]

theorem core_arithmetic_eq_lem_18482 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c T = ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z w x; simp [coreArithmeticDef_1650, ConvexMeasureNs1988.coreArithmeticDef_2494, ConvexMeasureNs1988.abelian_heights_le_lem]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]

def IsCoreArithmeticEqPred1214 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B Z W V'' X'' := fun z w => coreArithmeticDef_502 K (T z w)

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_2742 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c (IsCoreArithmeticEqPred1214 K T) = IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c T) := by
  funext z w x
  simp only [coreArithmeticDef_1650, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  split_ifs
  · exact sum_congr rfl fun _ _ => by ring
  · simp

def TensorLiouvilleNs146 (S : ConvexMeasureNs1988 B Z'' W' V'' X'') (y' : V'' → P) (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_zero_lem_622 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : IsCoreArithmeticEqPred1214 K (0 : ConvexMeasureNs1988 B Z W V X) = 0 :=
  funext fun _ => funext fun _ => core_arithmetic_eq_zero_lem_988 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_lem_16756 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : ConvexMeasureNs1988 B Z W V X) :
    IsCoreArithmeticEqPred1214 K (S + T) = IsCoreArithmeticEqPred1214 K S + IsCoreArithmeticEqPred1214 K T :=
  funext fun _ => funext fun _ => core_arithmetic_eq_lem_9226 K _ _

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_1924 {U : ConvexMeasureNs1988 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : ConvexMeasureNs1988 B Z W V X) : IsCoreArithmeticIffPred76 U (coreArithmeticDef_1650 f κ c T) = coreArithmeticDef_1650 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (IsCoreArithmeticIffPred76 U T) := by
  classical
  funext z w x
  simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, coreArithmeticDef_1650, mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') (fun _ => Z)).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm]
  refine sum_congr rfl fun z₀ _ => ?_
  rw [sum_eq_single (fun b => (z b).1) (fun z' _ hz => ?_) (by simp)]
  · simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Prod.ext_iff, true_and]
    split_ifs <;> ring
  · refine ite_eq_right fun h => hz (funext fun b => ?_)
    exact congrArg Prod.fst (h b)

open Classical in
theorem core_arithmetic_eq_lem_20654 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    convexMeasureDef_624 U (coreArithmeticDef_502 K T) = coreArithmeticDef_502 (fun (a : ∀ p, matrix_linear_mem_lem_2650 X' X'' p) (b : ∀ p, matrix_linear_mem_lem_2650 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K (fun v => a (.inr v)) fun v => b (.inr v))
      (convexMeasureDef_624 U T) := by
  funext a
  simp only [convexMeasureDef_624, coreArithmeticDef_502, sum_eq_lem_2378, core_arithmetic_eq_lem_5026, core_arithmetic_eq_lem_12196, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (fun v => a (.inl v)) (fun x _ hx => by simp [show (fun v => x v) ≠ _ from hx]) (by simp)]
  simp [mul_left_comm]

namespace TensorLiouvilleNs146
variable {S : ConvexMeasureNs1988 B Z'' W'' V'' X''} {T : ConvexMeasureNs1988 B Z W V X} {U : ConvexMeasureNs1988 B Z' W' V' X'} {y'' : V'' → P} {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem mvpoly_poly_eq_lem_20 : TensorLiouvilleNs146 (0 : ConvexMeasureNs1988 B Z'' W'' V'' X'') y'' T y := Or.inl rfl

theorem matrix_linear_ne_zero_lem_18 (h : TensorLiouvilleNs146 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  obtain h | ⟨f, κ, c, K, -, h⟩ := h
  · exact h0 h
  · exact h0 (by rw [h, core_arithmetic_eq_zero_lem_900, core_arithmetic_eq_zero_lem_622])

theorem trans (h : TensorLiouvilleNs146 S y'' T y) (h' : TensorLiouvilleNs146 T y U y') : TensorLiouvilleNs146 S y'' U y' := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  have hT := h.matrix_linear_ne_zero_lem_18 h0
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 hT
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  obtain ⟨f', κ', c', K', hK', rfl⟩ := h'.resolve_left hT
  rw [core_arithmetic_eq_lem_2742, core_arithmetic_eq_lem_17504]
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, funext fun z => funext fun w => sum_eq_lem_498 ..⟩

theorem core_arithmetic_prop_of_prod_lem_2 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      coreArithmeticDef_502 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : TensorLiouvilleNs146 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, ?_⟩
  funext z w x
  simp only [h, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, prod_eq_lem_96, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem core_arithmetic_prop_lem_212 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : CoreArithmeticClosureNs y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : TensorLiouvilleNs146 S y'' T y := by
  classical
  refine core_arithmetic_prop_of_prod_lem_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => ?_
  simp [h, coreArithmeticDef_502]

theorem core_arithmetic_eq_lem_8150 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : TensorLiouvilleNs146 (IsCoreArithmeticEqPred1214 K T) y'' T y :=
  core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) hK fun _ _ _ => by simp [IsCoreArithmeticEqPred1214]

theorem core_arithmetic_eq_lem_22936 {S : ConvexMeasureNs1988 B Z'' W'' V X} (h : S.CoreArithmeticNs24 T) : TensorLiouvilleNs146 S y T y := by
  classical
  obtain ⟨f, κ, c, rfl⟩ := core_arithmetic_iff_lem_448.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v _ _ h => h v rfl, ?_⟩
  funext z w x
  simp [IsCoreArithmeticEqPred1214, coreArithmeticDef_502]

theorem core_arithmetic_eq_lem_18900 {Y : V → Type} {S : ConvexMeasureNs1988 B Z W V Y} (h : S.TensorRestricts T) : TensorLiouvilleNs146 S y T y := by
  obtain ⟨L, h⟩ := h
  have : S = IsCoreArithmeticEqPred1214 (fun a b => ∏ v, L v (a v) (b v)) T := funext fun z => funext fun w => funext (h z w)
  exact this ▸ core_arithmetic_eq_lem_8150 (Loc.tensor_liouville_prop_lem_72 y L)

theorem core_arithmetic_prop_lem_2110 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : PlacedTensorLiouville.TensorRestricts S T) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y :=
  let ⟨L, h⟩ := h; core_arithmetic_eq_lem_18900 ⟨L, fun _ _ => h⟩

theorem abelian_heights_le_lem (u : B → Z → W) (θ : B → Z → ℚ) : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem u θ)) y T y :=
  core_arithmetic_eq_lem_22936 (core_arithmetic_iff_lem_448.2 ⟨_, _, _, (core_arithmetic_eq_lem_18482 (fun _ _ => ()) (fun b z _ => u b z) (fun b z _ => θ b z) T).symm⟩)

theorem core_arithmetic_exists_lem_802 {T' : ConvexMeasureNs1988 B Z W V X} (h : TensorLiouvilleNs146 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ TensorLiouvilleNs146 R y'' T y ∧ TensorLiouvilleNs146 R' y'' T' y := by
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, 0, by simp, mvpoly_poly_eq_lem_20, mvpoly_poly_eq_lem_20⟩
  · exact ⟨_, _, by rw [core_arithmetic_eq_lem_12788, core_arithmetic_eq_lem_16756], Or.inr ⟨f, κ, c, K, hK, rfl⟩, Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_mem_lem_1864 {ι : Type} (s : Finset ι) {T : ι → ConvexMeasureNs1988 B Z W V X} (h : TensorLiouvilleNs146 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → ConvexMeasureNs1988 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, TensorLiouvilleNs146 (R i) y'' (T i) y := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact ⟨0, by simp, fun _ => mvpoly_poly_eq_lem_20⟩
  refine ⟨fun i => IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => simp [core_arithmetic_eq_zero_lem_900, core_arithmetic_eq_zero_lem_622]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, core_arithmetic_eq_lem_12788, core_arithmetic_eq_lem_16756, ih]

theorem abs_eq_lem_612 (h : TensorLiouvilleNs146 S y'' T y) : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 U S) (Sum.elim y' y'') (IsCoreArithmeticIffPred76 U T) (Sum.elim y' y) := by
  classical
  obtain rfl | ⟨f, κ, c, K, hK, rfl⟩ := h
  · exact Or.inl (by funext z w x; simp [IsCoreArithmeticIffPred76, convexMeasureDef_624])
  have l : ∀ {E : Type} {Y : E → Type} (w : E → P), CoreArithmeticClosureNs (Sum.elim y' w) y'
      fun (a : ∀ p, matrix_linear_mem_lem_2650 X' Y p) v => a (.inl v) := fun w v a a' H => H (.inl v) rfl
  have r : ∀ {E : Type} {Y : E → Type} (w : E → P), CoreArithmeticClosureNs (Sum.elim y' w) w
      fun (a : ∀ p, matrix_linear_mem_lem_2650 X' Y p) v => a (.inr v) := fun w v a a' H => H (.inr v) rfl
  refine Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v _ _ h => h v rfl).core_arithmetic_eq_lem_8242 (l y) (l y'')).mul
    (hK.core_arithmetic_eq_lem_8242 (r y) (r y'')), Eq.trans ?_ (congrArg _ (core_arithmetic_eq_lem_1924 f κ c T))⟩
  funext z w
  exact core_arithmetic_eq_lem_20654 ..

theorem core_arithmetic_eq_lem_25006 : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 T U) (Sum.elim y y') (IsCoreArithmeticIffPred76 U T) (Sum.elim y' y) :=
  core_arithmetic_prop_lem_212 (.prodComm ..) Prod.swap (g := fun a => core_arithmetic_exists_of_log_surj_lem (fun v => a (.inr v)) fun v => a (.inl v))
    (fun v a a' H => by rcases v with v | v; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm ..

theorem core_arithmetic_prop_lem_688 [Fintype W'] (h : TensorLiouvilleNs146 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 S U) (Sum.elim y'' y') (IsCoreArithmeticIffPred76 T U) (Sum.elim y y') :=
  core_arithmetic_eq_lem_25006.trans (h.abs_eq_lem_612.trans core_arithmetic_eq_lem_25006)

end TensorLiouvilleNs146

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
