module

public import Proofs.TensorLiouville.CoreArithmeticNs3704TensorLiouvilleLe
public import Foundations.TensorSpectrum.Cone

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704

structure ConvexMeasureNs4 (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [zmodDef_224 : Fintype Z]
  [val_fld_4778 : Fintype W]
  [val_fld_646 : Fintype V]
  [val_fld_830 : DecidableEq V]
  [prop_fld_1054 : ∀ v, Fintype (X v)]
  T : ConvexMeasureNs1988 B Z W V X
  y : V → P

attribute [instance] ConvexMeasureNs4.zmodDef_224 ConvexMeasureNs4.val_fld_4778 ConvexMeasureNs4.val_fld_646 ConvexMeasureNs4.val_fld_830 ConvexMeasureNs4.prop_fld_1054

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem core_arithmetic_eq_lem_12334 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (U : ConvexMeasureNs1988 B Z' W' V' X')
    (S T : ConvexMeasureNs1988 B Z W V X) : IsCoreArithmeticIffPred76 U (S + T) = IsCoreArithmeticIffPred76 U S + IsCoreArithmeticIffPred76 U T := by
  funext z w x; simp only [IsCoreArithmeticIffPred76, convexMeasureDef_624, Pi.add_apply, mul_add]

theorem core_arithmetic_eq_lem_24106 [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) : TensorLiouvilleNs146 (matrix_eq_lem_1402 B c) y (matrix_eq_lem_1402 B c') y :=
  TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := Classical.arbitrary P) fun _ _ _ _ _ _ => rfl) fun _ _ _ => by
      simp [matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, coreArithmeticDef_502, h]

namespace ConvexMeasureNs4

instance : Mul (ConvexMeasureNs4 P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, matrix_linear_mem_lem_2650 S.X T.X, IsCoreArithmeticIffPred76 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (ConvexMeasureNs4 P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, matrix_eq_lem_1402 B 1, Empty.elim⟩⟩

abbrev linear_recurrence_eq_of_computable_lem (S : ConvexMeasureNs4 P B) (T : ConvexMeasureNs1988 B S.Z S.W S.V S.X) : ConvexMeasureNs4 P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : ConvexMeasureNs4 P B) : Prop := TensorLiouvilleNs146 S.T S.y T.T T.y

def size (S : ConvexMeasureNs4 P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : ConvexMeasureNs4 P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := TensorLiouvilleNs146.trans h h'
theorem Le.polynomial_rings_eq_lem_82 (h : S.Le T) (U : ConvexMeasureNs4 P B) : (U * S).Le (U * T) := TensorLiouvilleNs146.abs_eq_lem_612 h
theorem core_arithmetic_eq_lem_3746 (S T : ConvexMeasureNs4 P B) : (S * T).Le (T * S) := TensorLiouvilleNs146.core_arithmetic_eq_lem_25006
theorem Le.core_arithmetic_eq_lem_72 (h : S.Le T) (U : ConvexMeasureNs4 P B) : (S * U).Le (T * U) := TensorLiouvilleNs146.core_arithmetic_prop_lem_688 h

theorem core_arithmetic_eq_lem_5676 (S T U : ConvexMeasureNs4 P B) : (S * T * U).Le (S * (T * U)) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inl v))) (core_arithmetic_exists_of_log_surj_lem (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem abs_lt_lem_324 (S T U : ConvexMeasureNs4 P B) : (S * (T * U)).Le (S * T * U) :=
  (core_arithmetic_eq_lem_3746 ..).trans <| ((core_arithmetic_eq_lem_3746 T U).core_arithmetic_eq_lem_72 S).trans <| (core_arithmetic_eq_lem_5676 U T S).trans <|
    (core_arithmetic_eq_lem_3746 ..).trans ((core_arithmetic_eq_lem_3746 T S).core_arithmetic_eq_lem_72 U)

theorem core_arithmetic_eq_lem_9008 (S T U : ConvexMeasureNs4 P B) : (S * (T * U)).Le (T * (S * U)) :=
  (abs_lt_lem_324 ..).trans (((core_arithmetic_eq_lem_3746 S T).core_arithmetic_eq_lem_72 U).trans (core_arithmetic_eq_lem_5676 ..))

theorem core_arithmetic_eq_lem_10020 (S : ConvexMeasureNs4 P B) : (S * 1).Le S :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v)) (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem core_arithmetic_eq_lem_10558 (S : ConvexMeasureNs4 P B) : S.Le (S * 1) :=
  TensorLiouvilleNs146.core_arithmetic_prop_lem_212 (Equiv.prodPUnit _).symm (fun w => (w, ())) (g := fun a => core_arithmetic_exists_of_log_surj_lem a fun _ => ())
    (fun v a a' H => by rcases v with v | v; exacts [H v rfl, rfl]) fun _ _ _ => (mul_one _).symm

theorem core_arithmetic_eq_lem_14164 (S : ConvexMeasureNs4 P B) : (1 * S).Le S := (core_arithmetic_eq_lem_3746 ..).trans (core_arithmetic_eq_lem_10020 S)
theorem core_arithmetic_eq_lem_8512 (S : ConvexMeasureNs4 P B) : S.Le (1 * S) := (core_arithmetic_eq_lem_10558 S).trans (core_arithmetic_eq_lem_3746 ..)

theorem core_arithmetic_ne_zero_lem_636 [Nonempty P] (S : ConvexMeasureNs4 P B) (i c) : (S.linear_recurrence_eq_of_computable_lem (wittSubspaceDef_20 i c)).Le 1 :=
  (tensor_liouville_prop_lem_136 i c S.y Empty.elim).trans (core_arithmetic_eq_lem_24106 c one_ne_zero _)

theorem matrix_linear_le_lem_14 [Nonempty P] (h : S.T ≠ 0) : Le 1 S :=
  let ⟨z, w, x, h⟩ := core_arithmetic_iff_lem_264.1 h
  (core_arithmetic_eq_lem_24106 1 h _).trans (tensor_liouville_prop_lem_146 S.T S.y Empty.elim z w x)

end ConvexMeasureNs4

structure CoreArithmeticNs206 (f : ConvexMeasureNs4 P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : ConvexMeasureNs4 P B) (T T' : ConvexMeasureNs1988 B S.Z S.W S.V S.X), f (S.linear_recurrence_eq_of_computable_lem (T + T')) ≤ f (S.linear_recurrence_eq_of_computable_lem T) + f (S.linear_recurrence_eq_of_computable_lem T')

theorem CoreArithmeticNs206.congr {f : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 f) {S T : ConvexMeasureNs4 P B} (h1 : S.Le T) (h2 : T.Le S) : f S = f T :=
  le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem CoreArithmeticNs206.abelian_heights_le_lem_18 [Nonempty P] {f : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 f) (S : ConvexMeasureNs4 P B) : f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ t : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.linear_recurrence_eq_of_computable_lem (∑ i ∈ t, wittSubspaceDef_20 i (S.T i.1 i.2.1 i.2.2))) ≤ (t.card + 1) * f 1 := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using h.mono (S.linear_recurrence_eq_of_computable_lem 0) 1 TensorLiouvilleNs146.mvpoly_poly_eq_lem_20
    | insert i t hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi]
      have := h.mono _ _ (S.core_arithmetic_ne_zero_lem_636 i (S.T i.1 i.2.1 i.2.2))
      refine (h.add ..).trans ?_
      push_cast; linarith
  have := key univ
  rwa [← sum_eq_lem_1278] at this

theorem matrix_linear_le_lem_2090 [Nonempty P] : TensorSpectrum.Cone (fun S : ConvexMeasureNs4 P B => (S.size + 1 : ℝ)) {f | CoreArithmeticNs206 f} where
  closed := by
    have : {f : ConvexMeasureNs4 P B → ℝ | CoreArithmeticNs206 f} = (⋂ S, {f | 0 ≤ f S}) ∩ ((⋂ S, ⋂ T, ⋂ _ : ConvexMeasureNs4.Le S T, {f | f S ≤ f T}) ∩
        ⋂ S : ConvexMeasureNs4 P B, ⋂ T, ⋂ T', {f | f (S.linear_recurrence_eq_of_computable_lem (T + T')) ≤ f (S.linear_recurrence_eq_of_computable_lem T) + f (S.linear_recurrence_eq_of_computable_lem T')}) := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [this]
    exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)).inter <|
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)).inter <|
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S => add_nonneg (hf.1 S) (hg.1 S), fun S T h => add_le_add (hf.2 S T h) (hg.2 S T h),
    fun S T T' => by have := hf.3 S T T'; have := hg.3 S T T'; simp only [Pi.add_apply]; linarith⟩
  smul f hf a ha := ⟨fun S => mul_nonneg ha (hf.1 S), fun S T h => mul_le_mul_of_nonneg_left (hf.2 S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.3 S T T') ha).trans_eq (mul_add ..)⟩
  tr f hf U := ⟨fun S => hf.1 _, fun S T h => hf.2 _ _ (h.polynomial_rings_eq_lem_82 U), fun S T T' => by
    have := hf.3 (U * S) (IsCoreArithmeticIffPred76 U.T T) (IsCoreArithmeticIffPred76 U.T T')
    rwa [← core_arithmetic_eq_lem_12334] at this⟩
  comm f hf S T U := CoreArithmeticNs206.congr hf (ConvexMeasureNs4.core_arithmetic_eq_lem_9008 ..) (ConvexMeasureNs4.core_arithmetic_eq_lem_9008 ..)
  one f hf S := CoreArithmeticNs206.congr hf S.core_arithmetic_eq_lem_10020 S.core_arithmetic_eq_lem_10558
  IsMvpolyPolyCardExistsPred10 f hf U := ⟨hf.1 U, CoreArithmeticNs206.abelian_heights_le_lem_18 hf U⟩

theorem log_ne_zero_lem_2 [Nonempty P] {G : ℝ} (hG : 0 < G) {g : ConvexMeasureNs4 P B → ℝ} (h : CoreArithmeticNs206 g) (h1 : g 1 = 1)
    (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : TensorLiouvilleExtNs P B G, ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have pos : ∀ S : ConvexMeasureNs4 P B, S.T ≠ 0 → 0 < g S := fun S hS =>
    zero_lt_one.trans_le (h1 ▸ h.mono _ _ (ConvexMeasureNs4.matrix_linear_le_lem_14 hS))
  have IsAbsExistsPred156 : ∀ S T : ConvexMeasureNs4 P B, S.Le T → S.T ≠ 0 →
      (if S.T = 0 then 0 else G * Real.log (g S)) ≤ if T.T = 0 then 0 else G * Real.log (g T) := fun S T H hS => by
    rw [ite_eq_right hS, ite_eq_right (TensorLiouvilleNs146.matrix_linear_ne_zero_lem_18 H hS)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (pos S hS) (h.mono _ _ H)) hG.le
  refine ⟨⟨fun T y => if T = 0 then 0 else G * Real.log (g ⟨_, _, _, _, T, y⟩), fun y => ite_eq_left rfl,
    fun y H hS => IsAbsExistsPred156 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (TensorLiouvilleNs146.core_arithmetic_eq_lem_18900 H) hS,
    fun y H hS => IsAbsExistsPred156 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, y⟩ (TensorLiouvilleNs146.core_arithmetic_eq_lem_22936 H) hS, ?_, ?_, ?_, ?_⟩,
    fun S hS => ite_eq_right hS⟩
  · intro Z W Z' W' V X X' _ _ _ _ _ _ _ _ S T y hS hT
    rw [ite_eq_right hS, ite_eq_right hT, ite_eq_right (core_arithmetic_ne_zero_lem_108 hS hT), ← mul_add,
      ← Real.log_mul (pos _ hS).ne' (pos _ hT).ne', ← hm]
    exact congrArg (fun a => G * Real.log a) (h.congr (tensor_liouville_prop_lem_56 S T y) (tensor_liouville_prop_lem_174 S T y))
  · intro Z W V V' X _ _ _ _ _ _ _ f T y hT
    exact le_antisymm (IsAbsExistsPred156 ⟨_, _, _, _, _, y⟩ ⟨_, _, _, _, _, _⟩ (tensor_liouville_eq_lem_66 f T y) ((tensor_liouville_prop_lem_10 f T y).matrix_linear_ne_zero_lem_18 hT))
      (IsAbsExistsPred156 ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, y⟩ (tensor_liouville_prop_lem_10 f T y) hT)
  · intro V X _ _ _ T y hy
    split_ifs with hT
    · rfl
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
      rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
      exacts [⟨Classical.arbitrary P, fun v => isEmptyElim v⟩, ⟨y v, fun u => hy u v⟩]
    have : ConvexMeasureNs4.Le ⟨_, _, _, _, ConvexMeasureNs1988.coreArithmeticDef_2494 B T, y⟩ 1 :=
      TensorLiouvilleNs146.core_arithmetic_prop_of_prod_lem_2 (T := matrix_eq_lem_1402 B 1) (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (K := fun a _ => T a)
        (CoreArithmeticClosureNs2.core_arithmetic_eq_lem_236 (p := p) fun a a' _ _ H _ => congrArg T (funext fun v => H v (hp v))) fun _ _ _ => by
          simp [matrix_eq_lem_1402, ConvexMeasureNs1988.coreArithmeticDef_2494, coreArithmeticDef_502]
    rw [h.congr this (ConvexMeasureNs4.matrix_linear_le_lem_14 hT), h1, Real.log_one, mul_zero]
  · intro Z W V X _ _ _ _ _ S T y hS hT hST
    have e : ∀ U : ConvexMeasureNs1988 B Z W V X, U ≠ 0 → Real.exp ((if U = 0 then 0 else G * Real.log (g ⟨_, _, _, _, U, y⟩)) / G) =
        g ⟨_, _, _, _, U, y⟩ := fun U hU => by
      rw [ite_eq_right hU, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (pos _ hU)]
    rw [e _ hS, e _ hT, e _ hST]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3704
