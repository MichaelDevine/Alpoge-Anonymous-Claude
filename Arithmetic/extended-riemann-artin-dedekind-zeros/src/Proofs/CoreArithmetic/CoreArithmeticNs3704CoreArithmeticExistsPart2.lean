module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearMem
public import Proofs.CoreArithmetic.CoreArithmeticNs3704ClosureCoreArithmeticClosurePart2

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

theorem sum_eq_lem_2378 {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, matrix_linear_mem_lem_2650 X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (core_arithmetic_exists_of_log_surj_lem a b) := by
  rw [← (IsConvexMeasureIffPred10 X X').sum_comp, Fintype.sum_prod_type]; rfl

def convexMeasureDef_624 (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, matrix_linear_mem_lem_2650 X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def IsCoreArithmeticIffPred76 (S : ConvexMeasureNs1988 B Z W V X) (T : ConvexMeasureNs1988 B Z' W' V' X') : ConvexMeasureNs1988 B (Z × Z') (W × W') (V ⊕ V')
    (matrix_linear_mem_lem_2650 X X') :=
  fun z w => convexMeasureDef_624 (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem core_arithmetic_iff_lem_264 {T : ConvexMeasureNs1988 B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem core_arithmetic_ne_zero_lem_74 {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    convexMeasureDef_624 S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨core_arithmetic_exists_of_log_surj_lem a b, mul_ne_zero ha hb⟩

theorem core_arithmetic_ne_zero_lem_356 {S : ConvexMeasureNs1988 B Z W V X} {T : ConvexMeasureNs1988 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    IsCoreArithmeticIffPred76 S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := core_arithmetic_iff_lem_264.1 hS
  obtain ⟨z', w', x', h'⟩ := core_arithmetic_iff_lem_264.1 hT
  exact core_arithmetic_iff_lem_264.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), core_arithmetic_exists_of_log_surj_lem x x', mul_ne_zero h h'⟩

theorem core_arithmetic_iff_lem_528 {T : (∀ v, X v) → ℚ} : ConvexMeasureNs1988.coreArithmeticDef_2494 B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem core_arithmetic_eq_zero_lem_476 : ConvexMeasureNs1988.coreArithmeticDef_2494 B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def coreArithmeticDef_1650 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    ConvexMeasureNs1988 B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem core_arithmetic_prop_lem_2244 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : ConvexMeasureNs1988 B Z W V X) :
    (coreArithmeticDef_1650 f κ c T).CoreArithmeticNs24 T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem core_arithmetic_iff_lem_448 {S : ConvexMeasureNs1988 B Z'' W' V X} {T : ConvexMeasureNs1988 B Z W V X} : S.CoreArithmeticNs24 T ↔ ∃ f κ c, S =
    coreArithmeticDef_1650 f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact core_arithmetic_prop_lem_2244 f κ c T

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_17504 (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f' κ' c' (coreArithmeticDef_1650 f κ c T) = coreArithmeticDef_1650 (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext h_step_hyp_54474 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [coreArithmeticDef_1650, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem prod_eq_lem_96 (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : ConvexMeasureNs1988 B Z W V X) (z w x) :
    coreArithmeticDef_1650 (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [coreArithmeticDef_1650]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_12788 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c (S + T) = coreArithmeticDef_1650 f κ c S + coreArithmeticDef_1650 f κ c T := by
  funext z' w' x
  simp only [coreArithmeticDef_1650, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem core_arithmetic_eq_zero_lem_900 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    coreArithmeticDef_1650 f κ c (0 : ConvexMeasureNs1988 B Z W V X) = 0 := by
  funext z w x
  simp [coreArithmeticDef_1650]

theorem core_arithmetic_eq_lem_18482 (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c T = ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [coreArithmeticDef_1650, ConvexMeasureNs1988.coreArithmeticDef_2494, ConvexMeasureNs1988.abelian_heights_le_lem]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def IsCoreArithmeticEqPred1214 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : ConvexMeasureNs1988 B Z W V X) : ConvexMeasureNs1988 B Z W V'' X'' := fun z w =>
    coreArithmeticDef_502 K (T z w)

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_2742 (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : ConvexMeasureNs1988 B Z W V X) :
    coreArithmeticDef_1650 f κ c (IsCoreArithmeticEqPred1214 K T) = IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c T) := by
  funext z' w' a
  simp only [coreArithmeticDef_1650, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def TensorLiouvilleNs146 (S : ConvexMeasureNs1988 B Z'' W' V'' X'') (y' : V'' → P) (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_zero_lem_622 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : IsCoreArithmeticEqPred1214 K (0 : ConvexMeasureNs1988 B Z W V X) = 0 := by
  funext z w
  exact core_arithmetic_eq_zero_lem_988 K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem core_arithmetic_eq_lem_16756 (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : ConvexMeasureNs1988 B Z W V X) :
    IsCoreArithmeticEqPred1214 K (S + T) = IsCoreArithmeticEqPred1214 K S + IsCoreArithmeticEqPred1214 K T := by
  funext z w
  exact core_arithmetic_eq_lem_9226 K _ _

omit [Fintype Z''] in
theorem core_arithmetic_eq_lem_1924 {U : ConvexMeasureNs1988 B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : ConvexMeasureNs1988 B Z W V X) : IsCoreArithmeticIffPred76 U (coreArithmeticDef_1650 f κ c T) = coreArithmeticDef_1650 (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (IsCoreArithmeticIffPred76 U T) := by
  funext submoduleDef_176 ww x
  simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, coreArithmeticDef_1650, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (submoduleDef_176 b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem core_arithmetic_eq_lem_20654 (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    convexMeasureDef_624 U (coreArithmeticDef_502 K T) = coreArithmeticDef_502 (fun (a : ∀ p, matrix_linear_mem_lem_2650 X' X'' p) (b : ∀ p, matrix_linear_mem_lem_2650 X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (convexMeasureDef_624 U T) := by
  funext a
  simp only [convexMeasureDef_624, coreArithmeticDef_502, mul_sum]
  rw [sum_eq_lem_2378, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [core_arithmetic_eq_lem_5026, core_arithmetic_eq_lem_12196, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace TensorLiouvilleNs146
variable {S : ConvexMeasureNs1988 B Z'' W'' V'' X''} {T : ConvexMeasureNs1988 B Z W V X} {U : ConvexMeasureNs1988 B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem mvpoly_poly_eq_lem_20 : TensorLiouvilleNs146 (0 : ConvexMeasureNs1988 B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem matrix_linear_ne_zero_lem_18 (h : TensorLiouvilleNs146 S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [core_arithmetic_eq_zero_lem_900, core_arithmetic_eq_zero_lem_622])]

theorem trans (h : TensorLiouvilleNs146 S y'' T y) (h' : TensorLiouvilleNs146 T y U y') : TensorLiouvilleNs146 S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact mvpoly_poly_eq_lem_20
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [core_arithmetic_eq_zero_lem_900, core_arithmetic_eq_zero_lem_622])
  obtain ⟨-, -, x₀, -⟩ := core_arithmetic_iff_lem_264.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [core_arithmetic_eq_lem_2742, core_arithmetic_eq_lem_17504]; exact funext₂ fun z w => sum_eq_lem_498 K K' _⟩

theorem core_arithmetic_prop_of_prod_lem_2 (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      coreArithmeticDef_502 K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : TensorLiouvilleNs146 S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, IsCoreArithmeticEqPred1214, coreArithmeticDef_502, prod_eq_lem_96, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem core_arithmetic_prop_lem_212 (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : CoreArithmeticClosureNs y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : TensorLiouvilleNs146 S y'' T y := by
  exact core_arithmetic_prop_of_prod_lem_2 (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, coreArithmeticDef_502]

theorem core_arithmetic_eq_lem_8150 {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : TensorLiouvilleNs146 (IsCoreArithmeticEqPred1214 K T) y'' T y :=
    by
  exact core_arithmetic_prop_of_prod_lem_2 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [IsCoreArithmeticEqPred1214]

theorem core_arithmetic_eq_lem_22936 {S : ConvexMeasureNs1988 B Z'' W'' V X} (h : S.CoreArithmeticNs24 T) : TensorLiouvilleNs146 S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := core_arithmetic_iff_lem_448.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [IsCoreArithmeticEqPred1214, coreArithmeticDef_502]

theorem core_arithmetic_eq_lem_18900 {Y : V → Type} {S : ConvexMeasureNs1988 B Z W V Y} (h : S.TensorRestricts T) : TensorLiouvilleNs146 S y T y := by
  obtain ⟨L, hL⟩ := h
  exact core_arithmetic_prop_of_prod_lem_2 (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.tensor_liouville_prop_lem_72 y L)
    fun z w x => by simp [hL, coreArithmeticDef_502, PlacedTensorLiouville.tensorLiouvilleDef_120]

theorem core_arithmetic_prop_lem_2110 {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : PlacedTensorLiouville.TensorRestricts S T) :
    TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B S) y (ConvexMeasureNs1988.coreArithmeticDef_2494 B T) y := by
  exact core_arithmetic_eq_lem_18900 (h.imp fun A hA _ _ => hA)

theorem abelian_heights_le_lem (u : B → Z → W) (θ : B → Z → ℚ) : TensorLiouvilleNs146 (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem u θ)) y T y := by
  have := core_arithmetic_eq_lem_22936 (y := y) (core_arithmetic_prop_lem_2244 (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [core_arithmetic_eq_lem_18482] at this

theorem core_arithmetic_exists_lem_802 {T' : ConvexMeasureNs1988 B Z W V X} (h : TensorLiouvilleNs146 S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ TensorLiouvilleNs146 R y'' T y ∧ TensorLiouvilleNs146 R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, mvpoly_poly_eq_lem_20, mvpoly_poly_eq_lem_20⟩
  exact ⟨_, _, by rw [core_arithmetic_eq_lem_12788, core_arithmetic_eq_lem_16756], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem sum_mem_lem_1864 {ι : Type} (s : Finset ι) {T : ι → ConvexMeasureNs1988 B Z W V X}
    (h : TensorLiouvilleNs146 S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → ConvexMeasureNs1988 B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, TensorLiouvilleNs146 (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => mvpoly_poly_eq_lem_20⟩
  refine ⟨fun i => IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, core_arithmetic_eq_zero_lem_900, core_arithmetic_eq_zero_lem_622]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, core_arithmetic_eq_lem_12788, core_arithmetic_eq_lem_16756, ih]

theorem abs_eq_lem_612 (h : TensorLiouvilleNs146 S y'' T y) : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 U S) (Sum.elim y' y'') (IsCoreArithmeticIffPred76 U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [IsCoreArithmeticIffPred76, convexMeasureDef_624])
  rw [show IsCoreArithmeticIffPred76 U (IsCoreArithmeticEqPred1214 K (coreArithmeticDef_1650 f κ c T)) = IsCoreArithmeticEqPred1214 _ (IsCoreArithmeticIffPred76 U (coreArithmeticDef_1650 f κ c T)) from
    funext₂ fun z w => core_arithmetic_eq_lem_20654 _ K _, core_arithmetic_eq_lem_1924]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).core_arithmetic_eq_lem_8242
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.core_arithmetic_eq_lem_8242 (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem core_arithmetic_eq_lem_25006 : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 T U) (Sum.elim y y') (IsCoreArithmeticIffPred76 U T) (Sum.elim y' y) := by
  exact core_arithmetic_prop_lem_212 (Equiv.prodComm _ _) Prod.swap
    (g := fun x => core_arithmetic_exists_of_log_surj_lem (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem core_arithmetic_prop_lem_688 [Fintype W'] (h : TensorLiouvilleNs146 S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : TensorLiouvilleNs146 (IsCoreArithmeticIffPred76 S U) (Sum.elim y'' y') (IsCoreArithmeticIffPred76 T U) (Sum.elim y y') := by
  exact TensorLiouvilleNs146.trans core_arithmetic_eq_lem_25006 (TensorLiouvilleNs146.trans (abs_eq_lem_612 h) core_arithmetic_eq_lem_25006)

end TensorLiouvilleNs146

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
